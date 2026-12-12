"""Translation classes of occupied slots for a batch of vertical cuts.

An optimization of bundle.py. Each distinct left profile is paired with
the SUM of all corresponding right profiles. Right profiles themselves
are made once per translation class per pack, then indexed and added using
32-bit integers. Only exact zero columns of signed bytes can be skipped.
"""
from contextlib import ExitStack
from pathlib import Path
from collections import defaultdict
import argparse
import math
import time
import sys
import numpy as np
from bundle import Plan,compile_packed,fill_packed
from meet import Engine,align,make_groups,reverse,threads
from cuda_driver import Cuda,u64
from integer_mm import IntegerMM

def normalized(mask):
    """Normalize to minimum zero."""
    return mask//(mask&-mask)

def order_key(u,k):
    # Neighboring cyclic rotations often have the same normalized
    # complementary slots. This ordering promotes reuse on the right.
    return min((((u<<j)|(u>>(k-j)))&((1<<k)-1),j) for j in range(k))

def by_left(k,groups):
    parts=defaultdict(list)
    for h,uv,mm in groups:
        for (u,v),m in zip(uv,mm,strict=True):
            parts[normalized(int(u))].append((normalized(int(v)),h,m))
    for u in sorted(parts,key=lambda u:order_key(u,k)):
        lists=parts[u]
        h=max(r[1] for r in lists)
        masks=np.unique(np.concatenate([r[2] for r in lists]))
        yield u,h,masks,lists

def make_pack(items,n):
    # Normalize the columns on the left.  For each old column store
    # the unshifted mask on the right, and where the term must be added.
    left=[]
    right=defaultdict(list)
    cursor=0
    for h in sorted(set(i[1] for i in items)):
        rows=[]
        mm=[]
        for u,d,masks,lists in items:
            if h!=d:continue
            rows.append((u,0))
            mm.append(masks)
            for v,w,sub in lists:
                index=np.searchsorted(masks,sub)
                if not np.array_equal(masks[index],sub):
                    raise ArithmeticError("left inclusion")
                target=(index+cursor).astype(np.uint32)
                right[v].append((w,reverse(sub,w),target))
            cursor+=len(masks)
        left.append((h,np.asarray(rows,np.uint32),mm))
    if cursor!=n:
        raise ArithmeticError("missing column")
    bins=defaultdict(list)
    for v,lists in right.items():
        h=max(x[0] for x in lists)
        indices=np.concatenate([x[1] for x in lists])
        tgt=np.concatenate([x[2] for x in lists])
        bins[h].append((v,indices,tgt))
    other=[]
    for h,lists in sorted(bins.items()):
        pairs=np.array([(0,x[0]) for x in lists],np.uint32)
        other.append((h,pairs,[x[1] for x in lists],[x[2] for x in lists]))
    return left,other,align(cursor)

def layout(k,groups,capacity):
    items=[]
    count=0
    for u,h,masks,lists in by_left(k,groups):
        if len(masks)>capacity:
            raise ArithmeticError('increase --scratch or decrease --rows for wider packs')
        if count+len(masks)>capacity:
            yield make_pack(items,count)
            items=[]
            count=0
        items.append((u,h,masks,lists))
        count+=len(masks)
    if count:yield make_pack(items,count)

def right_profiles(gpu,dim,card,rows,pack,d,out,temp,ndig,overflow,buf,flags):
    # 'buf' is reused as the left digit matrix after this function returns.
    buf.clear(4*d*rows)
    for h,pairs,indices,targets in pack:
        cap=min((temp.size//4)>>h,max(1,int(2e10/math.factorial(dim))))
        if cap<1:raise ArithmeticError('histogram workspace too small')
        step=max(1,cap//rows)
        for p0 in range(0,len(pairs),step):
            p1=min(p0+step,len(pairs))
            if (p1-p0)<<h>=2**32:raise ArithmeticError('mask index capacity')
            idx=np.concatenate([m+((j-p0)<<h) for j,m in enumerate(indices[p0:p1],p0)])
            tgt=np.concatenate(targets[p0:p1])
            with gpu.c.upload(pairs[p0:p1]) as uv,gpu.c.upload(idx) as src,gpu.c.upload(tgt) as dst:
                for row0 in range(0,rows,cap):
                    width=min(rows-row0,cap)
                    nr=width*(p1-p0)
                    size=nr<<h
                    if size>=2**32 or nr*threads(dim)>=2**32 or width>65535:
                        raise ArithmeticError("32-bit kernel index capacity")
                    temp.clear(size*4)
                    gpu.run(f'hist{dim}',(nr*threads(dim)+127)//128,128,
                            [temp,card.at(4*row0),uv,width,h,nr,1])
                    if h:
                        gpu.run('zeta',(size+2047)//2048,256,[temp,size,min(h,11)])
                        if h>11:
                            z=size>>(h-11)
                            gpu.run(f'upper{h-11}',(z+255)//256,256,[temp,size])
                    gpu.run('fold_right',((len(idx)+127)//128,width),128,
                            [temp,src,dst,len(idx),h,width,d,buf.at(row0*d*4)])
    gpu.run('fold_digits',((d+255)//256,32),256,[buf,d,rows,ndig,out,overflow,flags])
    return np.bitwise_or.reduce(flags.get((32,d)),axis=0)

def run(plan,gpu,o):
    k,t=plan.k,plan.t
    pa,pb,da=plan.pa,plan.pb,plan.da
    bound=(k-t+1)*math.factorial(k-t)
    if bound+127>=2**31:raise ArithmeticError("right sum digit bound")
    db=1
    while 2*bound>=255**db:db+=1
    stride=plan.capacity
    skinny=align(int(stride*o.compact)) if o.compact else 0
    lx=max(pa*da,pb*4)*stride
    rx=pb*db*stride
    needed=lx+rx+(pa+pb)*skinny+o.workspace*2**20+4*plan.maxprod+plan.cells*8
    print('fold digits',da,db,'peak buffers GiB %.3f'%(needed/2**30),flush=True)
    if needed>o.limit*2**30:
        raise ValueError("device budget, reduce --rows or --scratch")
    if o.plan:return
    init=time.perf_counter()
    groups=make_groups(gpu,k,t)
    packs=list(layout(k,groups,stride))
    orig=sum(sum(map(len,g[2])) for g in groups)
    leftcols=sum(sum(sum(map(len,m)) for _,_,m in p) for p,q,_ in packs)
    rightcols=sum(sum(sum(map(len,m)) for _,_,m,_ in q) for p,q,_ in packs)
    lcount=sum(sum(len(v) for h,v,m in p) for p,q,_ in packs)
    rcount=sum(sum(len(v) for h,v,m,w in q) for p,q,_ in packs)
    if orig!=rightcols or lcount!=math.comb(k-1,t-1):
        raise ArithmeticError('missing terms')
    print('slot pairs',math.comb(k,t),'left',lcount,'right',rcount,'original terms',orig,
          'folded',leftcols,'packs',len(packs),
          'preparation seconds',round(time.perf_counter()-init,3),flush=True)
    del groups
    c=gpu.c
    start=last=time.perf_counter()
    with ExitStack() as ctx:
        def buf(size):return ctx.enter_context(c.buf(size))
        L,R=buf(lx),buf(rx)
        smallL,smallR=buf(pa*skinny),buf(pb*skinny)
        temp=buf(o.workspace*2**20)
        prod,res=buf(plan.maxprod*4),buf(plan.cells*8)
        flags,overflow=buf(32*stride*4),buf(4)
        index=[buf(4*stride) for _ in range(db)]
        res.clear()
        overflow.clear()
        right=ctx.enter_context(c.upload(plan.B))
        for block in plan.chunks:
            block.upload(ctx,c)
        if o.sample:
            packs=[packs[i] for i in np.linspace(0,len(packs)-1,o.sample,dtype=int)]
        done=full=0
        for j,(p,q,d) in enumerate(packs):
            active=right_profiles(gpu,k-t,right,pb,q,d,R,temp,db,overflow,L,flags)
            reduced=[]
            for y in range(db):
                ok=np.flatnonzero((active>>y)&1).astype(np.uint32)
                size=align(len(ok))
                if not size:
                    reduced.append((0,0))
                elif size<=skinny:
                    index[y].put(ok)
                    reduced.append((len(ok),size))
                else:
                    reduced.append((d,d))
            # Loop over blocks, retaining the full right matrix.
            for block in plan.chunks:
                fill_packed(gpu,t,block,p,d,L,temp,da,overflow)
                for y,(nz,dim) in enumerate(reduced):
                    full+=d
                    if not dim:continue
                    done+=dim
                    ry=R.at(pb*d*y)
                    if dim<d:
                        gpu.run('skinny',((dim+127)//128,pb),128,
                                [ry,smallR,index[y],nz,dim,d])
                        ry=smallR.at()
                    for x in range(da):
                        left=L.at(block.pad*d*x)
                        if dim<d:
                            gpu.run('skinny',((dim+127)//128,block.pad),128,
                                    [left,smallL,index[y],nz,dim,d])
                            left=smallL.at()
                        for cell0,rows,cols,col0 in block.jobs:
                            cells=rows*cols
                            gpu.mm.product(left,u64(ry.value+col0*dim),prod,
                                           align(rows),cols,dim)
                            gpu.run('accumulate',(cells+255)//256,256,
                                    [res.at(8*cell0),prod,cells,u64(255**(x+y))])
            if overflow.get(1)[0]:
                raise ArithmeticError("non-zero high digits, rerun with --full")
            c.sync()
            now=time.perf_counter()
            if now-last>40 or o.sample:
                print("progress fold",plan.label,f"{j+1}/{len(packs)}",
                      f"{now-start:.1f}s",f"fraction={done/full:.4f}",flush=True,file=sys.stderr)
                last=now
        if not o.sample:
            plan.save(res,o)
    print(plan.label,'retained digit columns',done,'of',full,
          'seconds',round(time.perf_counter()-start,3),flush=True)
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
    p.add_argument('--workspace',type=int,default=1500)
    p.add_argument('--scratch',type=int,default=8500)
    p.add_argument('--limit',type=float,default=24)
    p.add_argument('--compact',type=float,default=.4)
    p.add_argument('--compare',action='store_true')
    p.add_argument('--full',action='store_true')
    p.add_argument('--profile',action='store_true')
    p.add_argument('--plan',action='store_true')
    p.add_argument('--sample',type=int,default=0,help='time only this many packs, no files written')
    o=p.parse_args()
    if not 0<=o.compact<=1 or not 1<=o.rows<=65504:raise ValueError("arguments")
    plan=Plan(o)
    if o.plan:
        run(plan,None,o)
        return
    o.out.mkdir(parents=True,exist_ok=True)
    with Cuda(o.device) as c,IntegerMM() as mm:
        gpu=Engine(c,mm,o.profile)
        compile_packed(gpu)
        source=lambda f:Path(__file__).with_name(f+'.cu').read_text(encoding='ascii')
        names=['fold_right','fold_digits','skinny']
        gpu.fn.update(zip(names,c.load('\n'.join(map(source,['meet','fold','middle'])),names)))
        run(plan,gpu,o)

if __name__=='__main__':main()
