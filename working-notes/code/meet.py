"""Generate F(S) by a vertical cut, with an exact integer contraction on CUDA.

python code/meet.py --out scratch --first 10 --last 13 --device 0
python code/combine.py --out scratch --first 10 --last 13
See the computation note for the formulas and individual-table checks.
"""
from pathlib import Path
import argparse
import itertools
import math
import os
import sys
import time
import numpy as np
from cuda_driver import Cuda,u64
from integer_mm import IntegerMM

def subsets(n,r):
    if not 0<=r<=n or n>31:
        raise ValueError((n,r))
    return np.fromiter((sum(1<<i for i in p) for p in itertools.combinations(range(n),r)),
                       np.uint32,count=math.comb(n,r))

def tables(k,cutoff,width):
    # Orient the span so that bit width-1 is set and at most k//2 values
    # occur in [0,k). For t=cutoff, cut at the next selected value.
    if not (2<=cutoff<=k//2 and width in (2*k,2*k+1)):
        raise ValueError((k,cutoff,width))
    for t in range(cutoff,k//2+1):
        u=k-t
        for c in range(k,(width-u if t==cutoff else k)+1):
            A=np.sort(subsets(c,t))
            j=width-1-c
            if t==cutoff:
                B=(subsets(j-1,u-2)<<1) | ((1<<j)|1)
            else:
                B=subsets(j,u-1) | (1<<j)
            yield t,c,A,np.sort(B)

def key(k,t,c,width,cutoff):
    return f"k{k:02}-n{width:02}-T{cutoff:02}-a{t:02}-c{c:02}"

def default_T(k):
    return max(2,(k-3)//2)

def digits(n):
    d=1
    while 2*math.factorial(n)>=255**d:
        d+=1
    return d

def threads(n):
    r=1 if n<5 else 2 if n==5 else 3 if n<=7 else 5
    prefix=math.factorial(n)//math.factorial(r)
    return next((v for m,v in ((1,1),(4,4),(16,16),(64,32),(256,64)) if prefix<=m),128)

def align(n,d=32):
    return (int(n)+d-1)//d*d

def reverse(x,k):
    x=np.asarray(x)
    y=np.zeros_like(x)
    for _ in range(k):
        y=(y<<1)|(x&1)
        x=x>>1
    return y

def make_groups(gpu,k,t):
    # For U,Vrev remove exactly those outside strips in which the opposite
    # side cannot have any labels. 'h' remaining bits suffice on both sides.
    U=subsets(k,t)
    V=reverse(((1<<k)-1)^U,k)
    bits=np.maximum(0,k-1-np.bitwise_count((U&-U)-1).astype(int)
                    -np.bitwise_count((V&-V)-1).astype(int))
    groups=[]
    for h0 in np.unique(bits):
        h=int(h0)
        uv=np.ascontiguousarray(np.stack((U[bits==h],V[bits==h]),axis=1))
        perms=[]
        step=max(1,2**24>>h)
        with gpu.c.upload(uv) as pairs,gpu.c.buf(min(step,len(uv))<<h) as avail:
            for p0 in range(0,len(uv),step):
                size=min(step,len(uv)-p0)<<h
                gpu.run('allowed',(size+255)//256,256,[pairs.at(8*p0),h,size,avail])
                flags=avail.get(size,np.uint8)
                cuts=flags.reshape((-1,1<<h)).sum(axis=1,dtype=np.uint32).cumsum()
                arr=np.flatnonzero(flags).astype(np.uint32)&((1<<h)-1)
                perms.extend(np.split(arr,cuts[:-1].astype(np.intp)))
        groups.append((h,uv,perms))
    if sum(len(uv) for _,uv,_ in groups)!=math.comb(k,t):
        raise ArithmeticError("missing slot pairs")
    return groups

class Engine:
    def __init__(self,c,mm,log=False):
        self.c=c
        self.mm=mm
        names=['allowed','zeta','gather','accumulate']+[f'hist{i}' for i in range(1,13)]
        names += [f'upper{i}' for i in range(1,8)]
        code=Path(__file__).with_suffix('.cu').read_text(encoding='ascii')
        self.fn=dict(zip(names,c.load(code,names)))
        self.log=log
        self.times={}
    def run(self,name,grid,block,args):
        if self.log:
            self.c.sync()
            ts=time.perf_counter()
        self.c.launch(self.fn[name],grid,block,args)
        if self.log:
            self.c.sync()
            self.times[name]=self.times.get(name,0)+time.perf_counter()-ts

def layout(groups,capacity):
    # Each emitted pack is a list of consecutive slot-pair batches. The
    # per-pair profile masks will be the shared dimension of the product.
    pack=[]
    N=0
    for h,uv,masks in groups:
        start=0
        for j,m in enumerate(masks):
            if len(m)>capacity:
                raise ArithmeticError("increase profile capacity")
            if N+len(m)>capacity:
                if j>start:
                    pack.append((h,uv[start:j],masks[start:j]))
                yield pack,align(N)
                N=0
                pack=[]
                start=j
            N+=len(m)
        if start<len(uv):
            pack.append((h,uv[start:],masks[start:]))
    if pack:
        yield pack,align(N)

def fill(gpu,side,card,nsets,dim,pad,pack,stride,out,temp,ndig,overflow):
    out.clear(pad*stride*ndig)
    offset=0
    maxcells=max(1, int(2e10/math.factorial(dim)))
    for h,uv,masks in pack:
        cap=min((temp.size//4)>>h, maxcells)
        step=max(1,cap//nsets)
        if cap<1:
            raise ArithmeticError("histogram workspace too small")
        for p0 in range(0,len(uv),step):
            p1=min(p0+step,len(uv))
            idx=np.concatenate([m+((j-p0)<<h) for j,m in enumerate(masks[p0:p1],p0)])
            with gpu.c.upload(uv[p0:p1]) as pairs,gpu.c.upload(idx) as index:
                for row0 in range(0,nsets,cap):
                    width=min(nsets-row0,cap)
                    nr=width*(p1-p0)
                    size=nr<<h
                    if size>=2**32 or nr*threads(dim)>=2**32:
                        raise ArithmeticError("32-bit kernel index capacity")
                    temp.clear(size*4)
                    gpu.run(f'hist{dim}',(nr*threads(dim)+127)//128,128,
                            [temp,card.at(4*row0),pairs,width,h,nr,side])
                    if h:
                        gpu.run('zeta',(size+2047)//2048,256,[temp,size,min(h,11)])
                        if h>11:
                            z=size>>(h-11)
                            gpu.run(f'upper{h-11}',(z+255)//256,256,[temp,size])
                    gpu.run('gather',((len(idx)+127)//128,width),128,
                            [temp,index,len(idx),h,width,side,stride,offset,
                             u64(stride*pad),ndig,out.at(row0*stride),overflow])
            offset+=len(idx)
    if align(offset)!=stride:
        raise ArithmeticError("inconsistent profile width")

def contract(gpu,k,t,A,B,groups,progress='',memory_mb=1800,large=False):
    a,b=len(A),len(B)
    u=k-t
    if max(t,u)>12 or min(t,u)<1 or max(a,b)>65535 or k>18:
        raise ValueError((k,t,a,b))
    pa,pb=align(a),align(b)
    da,db=digits(t),digits(u)
    if large:
        # Two balanced bytes often suffice for the eight-slot tables.
        # Every discarded carry is checked on the device before any save.
        if t==8: da=2
        if u==8: db=2
    if pa*pb>=2**32:
        raise ArithmeticError("output index capacity")
    cells=pa*pb
    inner=min(65536,((9 if large else 5)*2**30//(pa*da+pb*db))//32*32)
    packs=list(layout(groups,inner))
    stride=max(v for _,v in packs)
    workspace=memory_mb*2**20
    workspace=min(workspace, 4*(max(len(uv)*max(a,b)*(1<<h) for h,uv,_ in groups)))
    started=last=time.perf_counter()
    with gpu.c.upload(A) as ca, gpu.c.upload(B) as cb, \
         gpu.c.buf(cells*8) as res, gpu.c.buf(cells*4) as prod, \
         gpu.c.buf(pa*stride*da) as L, gpu.c.buf(pb*stride*db) as R, \
         gpu.c.buf(workspace) as stage, gpu.c.buf(4) as overflow:
        res.clear()
        overflow.clear()
        for j,(pack,d) in enumerate(packs):
            fill(gpu,0,ca,a,t,pa,pack,d,L,stage,da,overflow)
            fill(gpu,1,cb,b,u,pb,pack,d,R,stage,db,overflow)
            if overflow.get(1)[0]:
                raise ArithmeticError("non-zero high digits, rerun without --large")
            for x in range(da):
                for y in range(db):
                    gpu.mm.product(L.at(pa*d*x),R.at(pb*d*y),prod,pa,pb,d)
                    gpu.run('accumulate',(cells+255)//256,256,
                            [res,prod,cells,u64(255**(x+y))])
            gpu.c.sync()
            now=time.perf_counter()
            if progress and now-last>40:
                print("progress",progress,f"{j+1}/{len(packs)}",
                      f"{now-started:.1f}s",flush=True,file=sys.stderr)
                last=now
        ans=res.get((pa,pb),np.uint64)
    if np.any(ans[a:]) or np.any(ans[:,b:]):
        raise ArithmeticError("nonzero padding")
    ans=ans[:a,:b].copy()
    if int(ans.min())<1 or int(ans.max())>math.factorial(k):
        raise ArithmeticError("F outside [1,k!]")
    return ans

def save_table(path,v):
    temp=path.with_suffix('.partial')
    with temp.open('wb') as f:
        np.save(f,v,allow_pickle=False)
    os.replace(temp,path)

def run_tables(o):
    o.out.mkdir(parents=True,exist_ok=True)
    with Cuda(o.device) as c, IntegerMM() as mm:
        gpu=Engine(c,mm,o.profile)
        for k in range(o.first,o.last+1):
            w=2*k+int(not (o.end_even and k==o.last))
            T=o.T or default_T(k)
            previous=None
            for t,x,A,B in tables(k,T,w):
                if o.only is not None and t!=o.only:
                    continue
                if o.cut is not None and x!=o.cut:
                    continue
                name=key(k,t,x,w,T)
                dest=o.out/(name+'.npy')
                if dest.exists() and not o.redo:
                    print('reusing',name,flush=True)
                    continue
                if t!=previous:
                    groups=make_groups(gpu,k,t)
                    previous=t
                    print(f"profiles k={k} t={t} slots={math.comb(k,t)} "
                           f"terms={sum(sum(map(len,g[2])) for g in groups)}",flush=True)
                start=time.perf_counter()
                gpu.times={}
                # Tile very wide, short products. This also bounds WDDM dispatch time.
                maxrows=max(2048,min(49152,(1600*2**20)//(4<<(k-1)),
                                     (200000000//align(len(B)))//32*32))
                if o.large:
                    maxrows=min(49152,(600000000//align(len(B)))//32*32)
                blocks=[]
                for i in range(0,len(A),maxrows):
                    block=contract(gpu,k,t,A[i:i+maxrows],B,groups,name,o.workspace,o.large)
                    blocks.append(block)
                val=blocks[0] if len(blocks)==1 else np.vstack(blocks)
                save_table(dest,val)
                print(name,*val.shape,'range',val.min(),val.max(),
                      'sum64',int(val.sum(dtype=np.uint64)),
                      'seconds',round(time.perf_counter()-start,3),flush=True)
                if o.profile:
                    print('kernel_seconds',dict((x,round(y,4)) for x,y in gpu.times.items()),flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--first',type=int,default=10)
    p.add_argument('--last',type=int,default=13)
    p.add_argument('--T',type=int)
    p.add_argument('--end-even',action='store_true')
    p.add_argument('--only',type=int)
    p.add_argument('--cut',type=int)
    p.add_argument('--workspace',type=int,default=1800)
    p.add_argument('--device',type=int,default=0)
    p.add_argument('--large',action='store_true',help='larger products on 32-GiB devices')
    p.add_argument('--redo',action='store_true')
    p.add_argument('--profile',action='store_true')
    o=p.parse_args()
    if not (4<=o.first<=o.last<=18):
        p.error('requires 4<=first<=last<=18')
    run_tables(o)
if __name__=='__main__':
    main()
