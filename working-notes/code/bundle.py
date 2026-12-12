"""Batched vertical cuts, normalization by translation and packed transforms.

This computes exactly the same tables as meet.py. Its output is checked
against independent tables with --compare. Only t <= 8 is supported here.
Example:
  python code/bundle.py --k 17 --lo 18 --hi 25 --out tables --device 0
"""
import argparse
from contextlib import ExitStack
import math
from pathlib import Path
import sys
import time
import numpy as np
from cuda_driver import Cuda,u64
from integer_mm import IntegerMM
from meet import Engine,align,default_T,digits,fill,key,layout,make_groups,save_table,subsets,tables,threads

def compile_packed(gpu):
    path=Path(__file__).with_suffix('.cu')
    source=("#define PACKED_PROFILE\n"+path.with_name('meet.cu').read_text(encoding='ascii')
            +"\n"+path.read_text(encoding='ascii'))
    names=['expand']+[f'hist{i}' for i in range(1,9)]
    funcs=gpu.c.load(source,names)
    gpu.fn['expand']=funcs[0]
    for i,f in enumerate(funcs[1:],1):
        gpu.fn[f'packed{i}']=f

class Chunk:
    def __init__(self,base,top):
        shift=np.arange(top,dtype=np.uint32)[:,None]
        count=top-np.frexp(base)[1]+1
        shift=shift[:int(count.max())]
        legal=shift<count[None,:]
        self.pos=np.full(legal.shape,2**32-1,dtype=np.uint32)
        expanded=(base[None,:]<<shift)[legal]
        order=np.argsort(expanded)
        self.pos[legal]=np.argsort(order)
        self.expanded=expanded[order]
        self.base=base
        self.pad=align(len(expanded))
        self.jobs=[]
    def upload(self,context,cuda):
        self.dbase=context.enter_context(cuda.upload(self.base))
        self.dpos=context.enter_context(cuda.upload(self.pos))

def chunks(k,t,top,maxrows):
    # Exactly one base mask per translation class, with bit zero set.
    base=(np.sort(subsets(top-1,t-1))<<1)|1
    lengths=top+1-np.frexp(base)[1].astype(np.int64)
    ends=lengths.cumsum()
    start=0
    while start<len(base):
        bound=(ends[start-1] if start else 0)+maxrows
        stop=int(np.searchsorted(ends,bound,side='right'))
        if stop<=start:
            raise ValueError("row budget too small")
        block=Chunk(base[start:stop],top)
        yield block
        start=stop

def fill_packed(gpu,t,chunk,pack,stride,out,temp,ndig,overflow,packed=True):
    nsets=len(chunk.base)
    out.clear(chunk.pad*stride*ndig)
    offset=0
    for h,uv,masks in pack:
        bits=max(h-1,0) if packed else h
        cap=min((temp.size//4)>>bits,max(1,int(2e10/math.factorial(t))))
        if cap<1:
            raise ArithmeticError("packed workspace too small")
        step=max(1,cap//nsets)
        for p0 in range(0,len(uv),step):
            p1=min(p0+step,len(uv))
            idx=np.concatenate([m+((j-p0)<<h) for j,m in enumerate(masks[p0:p1],p0)])
            with gpu.c.upload(uv[p0:p1]) as pairs,gpu.c.upload(idx) as index:
                for row0 in range(0,nsets,cap):
                    width=min(nsets-row0,cap)
                    nr=width*(p1-p0)
                    size=nr<<bits
                    if size>=2**32 or nr*threads(t)>=2**32 or width>65535:
                        raise ArithmeticError("kernel index capacity")
                    temp.clear(size*4)
                    gpu.run(f'packed{t}' if packed else f'hist{t}',(nr*threads(t)+127)//128,128,
                            [temp,chunk.dbase.at(4*row0),pairs,width,h,nr,0])
                    if bits:
                        gpu.run('zeta',(size+2047)//2048,256,[temp,size,min(bits,11)])
                        if bits>11:
                            z=size>>(bits-11)
                            gpu.run(f'upper{bits-11}',(z+255)//256,256,[temp,size])
                    gpu.run('expand',((len(idx)+127)//128,width),128,
                            [temp,index,len(idx),h,width,stride,offset,
                             u64(stride*chunk.pad),ndig,out,overflow,
                             chunk.dpos,row0,nsets,len(chunk.pos)])
            offset+=len(idx)
    if align(offset)!=stride:
        raise ArithmeticError("inconsistent profile width")

class Plan:
    def __init__(self,o):
        k,w,t=o.k,2*o.k+int(not o.end_even),o.T or default_T(o.k)
        hi=o.hi if o.hi else w-k+t
        lo=o.lo if o.lo else k
        if not (4<=k<=18 and 2<=t<=min(k//2,8) and k-t<=12 and k<=lo<=hi<=w-k+t):
            raise ValueError((k,w,t,lo,hi))
        self.k,self.w,self.t,self.lo,self.hi=k,w,t,lo,hi
        self.chunks=list(chunks(k,t,hi,o.rows))
        self.tables=[]
        bset=[]
        col=0
        self.cells=self.maxprod=0
        for d,c,A,B in tables(k,t,w):
            if d!=t or not lo<=c<=hi:continue
            origin=self.cells
            cols=align(len(B))
            pieces=[]
            for block in self.chunks:
                rows=int(np.searchsorted(block.expanded,1<<c))
                if rows:
                    pieces.append(block.expanded[:rows])
                    block.jobs.append((self.cells,rows,cols,col))
                    self.cells+=rows*cols
                    self.maxprod=max(self.maxprod,align(rows)*cols)
            masks=np.concatenate(pieces)
            order=np.argsort(masks)
            if not np.array_equal(masks[order],A):
                raise ArithmeticError("translation partition mismatch")
            self.tables.append((key(k,t,c,w,t),origin,len(A),len(B),cols,order))
            # Pad with one valid distance set. Padded columns are ignored.
            bset.append(np.pad(B,(0,cols-len(B)),mode='edge'))
            col+=cols
        self.B=np.concatenate(bset)
        self.pa=max(b.pad for b in self.chunks)
        self.pb=len(self.B)
        if self.pa>65536 or self.pb>65535 or self.maxprod>=2**32:
            raise ValueError("shrink row budget or divide the cuts into multiple groups")
        self.da=2 if t==8 and not o.full else digits(t)
        self.db=digits(k-t)
        m=o.scratch*2**20//(self.pa*self.da+self.pb*self.db)
        self.capacity=min(65536,m//32*32)
        if self.capacity<1:
            raise ValueError("not enough memory")
        needed=(self.cells*8+self.maxprod*4+o.workspace*2**20+
                self.capacity*(self.pa*self.da+self.pb*self.db))
        self.label=f"k{k}-n{w}-a{t}-c{lo}-{hi}"
        print(self.label,'expanded',sum(len(b.expanded) for b in self.chunks),
              'base',sum(len(b.base) for b in self.chunks),
              'chunks',len(self.chunks),'jobs',sum(len(b.jobs) for b in self.chunks),
              'right',self.pb,'cells',self.cells,'maxprod',self.maxprod,
              'capacity',self.capacity,'device GiB %.3f'%(needed/2**30),flush=True)
        if needed>o.limit*2**30:
            raise ValueError("requested storage above specified limit, subdivide the cuts")
    def save(self,res,o):
        for name,origin,a,b,pb,order in self.tables:
            raw=res.get((a,pb),np.uint64,offset=origin*8)
            val=raw[order,:b]
            if int(val.min())<1 or int(val.max())>math.factorial(self.k):
                raise ArithmeticError("F outside [1,k!]")
            path=o.out/(name+'.npy')
            if o.compare or path.exists():
                other=np.load(path,mmap_mode='r')
                if not np.array_equal(val,other):
                    raise ArithmeticError("table mismatch "+name)
                status="identical"
            else:
                save_table(path,val)
                status="saved"
            print(name,*val.shape,'range',val.min(),val.max(),
                  'sum64',int(val.sum(dtype=np.uint64)),status,flush=True)

    def run(self,gpu,o):
        k,t=self.k,self.t
        pa,pb,da,db=self.pa,self.pb,self.da,self.db
        init=time.perf_counter()
        groups=make_groups(gpu,k,t)
        packs=list(layout(groups,self.capacity))
        stride=max(d for _,d in packs)
        print('terms',sum(sum(map(len,g[2])) for g in groups),'packs',len(packs),
              'preparation seconds',round(time.perf_counter()-init,3),flush=True)
        start=last=time.perf_counter()
        with ExitStack() as ctx:
            c=gpu.c
            def buf(size):return ctx.enter_context(c.buf(size))
            R,L=buf(pb*stride*db),buf(pa*stride*da)
            temp=buf(o.workspace*2**20)
            prod,res=buf(self.maxprod*4),buf(self.cells*8)
            overflow=buf(4)
            res.clear()
            overflow.clear()
            right=ctx.enter_context(c.upload(self.B))
            for block in self.chunks:
                block.upload(ctx,c)
            for j,(pack,d) in enumerate(packs):
                fill(gpu,1,right,pb,k-t,pb,pack,d,R,temp,db,overflow)
                for block in self.chunks:
                    fill_packed(gpu,t,block,pack,d,L,temp,da,overflow)
                    for cell0,rows,cols,col0 in block.jobs:
                        cells=rows*cols
                        for x in range(da):
                            for y in range(db):
                                gpu.mm.product(L.at(block.pad*d*x),R.at((pb*y+col0)*d),
                                               prod,align(rows),cols,d)
                                gpu.run('accumulate',(cells+255)//256,256,
                                        [res.at(8*cell0),prod,cells,u64(255**(x+y))])
                if overflow.get(1)[0]:
                    raise ArithmeticError("non-zero high digits, rerun with --full")
                c.sync()
                now=time.perf_counter()
                if now-last>40:
                    print("progress",self.label,f"{j+1}/{len(packs)}",
                          f"{now-start:.1f}s",flush=True,file=sys.stderr)
                    last=now
            self.save(res,o)
        print(self.label,'seconds',round(time.perf_counter()-start,3),flush=True)
        if o.profile:
            print('kernel_seconds',dict((x,round(y,4)) for x,y in gpu.times.items()),flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--device',type=int,default=0)
    p.add_argument('--k',type=int,required=True)
    p.add_argument('--T',type=int)
    p.add_argument('--end-even',action='store_true')
    p.add_argument('--lo',type=int)
    p.add_argument('--hi',type=int)
    p.add_argument('--rows',type=int,default=49152)
    p.add_argument('--workspace',type=int,default=1500,help='MiB for histogram batches')
    p.add_argument('--scratch',type=int,default=8500,help='MiB for byte profiles')
    p.add_argument('--limit',type=float,default=23,help='device GiB limit')
    p.add_argument('--compare',action='store_true')
    p.add_argument('--full',action='store_true')
    p.add_argument('--profile',action='store_true')
    p.add_argument('--plan',action='store_true')
    o=p.parse_args()
    plan=Plan(o)
    if o.plan:return
    o.out.mkdir(parents=True,exist_ok=True)
    with Cuda(o.device) as c,IntegerMM() as mm:
        gpu=Engine(c,mm,o.profile)
        compile_packed(gpu)
        plan.run(gpu,o)

if __name__=='__main__':
    main()
