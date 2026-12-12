"""Exact balanced even-width table. Uses the symmetry of opposite slot sets.

Generate k=18, t=9, c=18, width 36:
 python code/middle.py --out tables --k 18 --device 0
Requires a high-memory CUDA GPU for the largest sizes.
"""
import argparse
from contextlib import ExitStack
from pathlib import Path
import sys
import time
import math
import numpy as np
from meet import Engine,align,digits,key,make_groups,reverse,save_table,subsets
from bundle import chunks,fill_packed
from cuda_driver import Cuda,u64
from integer_mm import IntegerMM

def mirror_pack(h,uv,masks):
    return h,np.ascontiguousarray(uv,dtype=np.uint32),masks

def paired_layout(groups,capacity):
    pack=[]
    count=0
    for h,uv,masks in groups:
        index={int(pair[0]):i for i,pair in enumerate(uv)}
        slot=[]
        selected=[]
        for i,pair in enumerate(uv):
            j=index[int(pair[1])]
            if j<i:continue
            if uv[j,1]!=uv[i,0] or len(masks[j])!=len(masks[i]):
                raise ArithmeticError('partner mismatch')
            part=[i,j] if i!=j else [i]
            size=len(part)*len(masks[i])
            if size>capacity:
                if i==j:
                    raise ValueError(f'self-paired set needs {size} columns')
                if slot:pack.append(mirror_pack(h,slot,selected))
                if pack:yield pack,align(count)
                count=0
                pack=[]
                slot=[]
                selected=[]
                if not np.array_equal(np.sort(reverse(masks[i],h)),masks[j]):
                    raise ArithmeticError('mask partition mismatch')
                for start in range(0,len(masks[i]),capacity//2):
                    left=masks[i][start:start+capacity//2]
                    right=np.sort(reverse(left,h))
                    yield [mirror_pack(h,[uv[i],uv[j]],[left,right])],align(2*len(left))
                continue
            if size+count>capacity:
                if slot:pack.append(mirror_pack(h,slot,selected))
                yield pack,align(count)
                count=0
                pack=[]
                slot=[]
                selected=[]
            for r in part:
                slot.append(uv[r])
                selected.append(masks[r])
            count+=size
        if slot:pack.append(mirror_pack(h,slot,selected))
    if pack:yield pack,align(count)

def mirror(pack,d):
    # Map column j to the column for the opposite slot set and reversed P.
    # The high bit removes the sign carried by the left factor.
    out=np.arange(d,dtype=np.uint32)
    cur=0
    for h,uv,pm in pack:
        lookup={int(a):i for i,(a,b) in enumerate(uv)}
        starts=np.r_[0,np.cumsum([len(m) for m in pm])]
        for i,(a,b) in enumerate(uv):
            j=lookup[int(b)]
            target=reverse(pm[i],h)
            p=np.searchsorted(pm[j],target)
            if not np.array_equal(pm[j][p],target):
                raise ArithmeticError("mask reflection mismatch")
            sign=(np.bitwise_count(pm[i]).astype(np.uint32)&1)<<31
            out[cur+starts[i]:cur+starts[i+1]]=(p+starts[j]+cur).astype(np.uint32)|sign
        cur+=int(starts[-1])
    pos=out&65535
    if align(cur)!=d or not np.array_equal(pos[pos],np.arange(d)):
        raise ArithmeticError('not an involution')
    return out

def multiply(gpu,block,B,groups,o):
    k=o.k
    t=k//2
    a,b=len(block.expanded),len(B)
    pa,pb=block.pad,align(b)
    if not (np.array_equal(block.expanded,np.sort(subsets(k,t))) and
            np.array_equal(block.expanded[-b:],B) and
            a<=65535 and pa*pb<2**32):
        raise ArithmeticError('geometry')
    digs=digits(t)
    packs=list(paired_layout(groups,o.capacity))
    terms=sum(sum(map(len,g[2])) for g in groups)
    if terms!=sum(sum(sum(map(len,g[2])) for g in pack) for pack,_ in packs):
        raise ArithmeticError('pack count')
    stride=max(n for _,n in packs)
    tile=min(pa,align(o.tile))
    skinny=align(stride//4)
    if o.no_compact or digs<3:skinny=0
    if o.test_compact:skinny=stride
    nflag=32
    need=(pa+pb)*(digs*stride+skinny)+pa*pb*8+tile*pb*4+o.workspace*2**20
    print('k',k,'sets',a,b,'normalized',len(block.base),'slots',math.comb(k,t),
          'terms',terms,'packs',len(packs),'device GiB %.3f'%(need/2**30),flush=True)
    if need>o.limit*2**30:
        raise ValueError("reduce capacity")
    c=gpu.c
    init=last=time.perf_counter()
    with ExitStack() as ctx:
        def buf(size):return ctx.enter_context(c.buf(size))
        block.upload(ctx,c)
        L,R=buf(pa*stride*digs),buf(pb*stride*digs)
        smallL,smallR=buf(pa*skinny),buf(pb*skinny)
        work=buf(o.workspace*2**20)
        res=buf(pa*pb*8)
        prod=buf(tile*pb*4)
        overflow=buf(4)
        col=buf(stride*4)
        flags=buf(nflag*stride*4)
        res.clear()
        overflow.clear()
        done=orig=0
        def active(ptr,rows,d):
            gpu.run('active',((d+255)//256,nflag),256,[ptr,rows,d,flags])
            return flags.get((nflag,d)).any(axis=0)
        def gemm(left,right,width,x,y):
            for i in range(0,pa,tile):
                nr=min(tile,pa-i)
                cells=nr*pb
                gpu.mm.product(u64(left.value+i*width),right,prod,nr,pb,width)
                gpu.run('accumulate',(cells+255)//256,256,
                        [res.at(8*i*pb),prod,cells,u64(255**(x+y))])
        for it,(pack,d) in enumerate(packs):
            fill_packed(gpu,t,block,pack,d,L,work,digs,overflow,packed=False)
            mapping=mirror(pack,d)
            col.put(mapping)
            gpu.run('partner',((d+255)//256,pb,digs),256,[L,R,col,d,pa,pb,a,b])
            if overflow.get(1)[0]:
                raise ArithmeticError('unexpected high digit')
            if skinny:
                al=active(L.at(pa*d*(digs-1)),pa,d)
                ar=active(R.at(pb*d*(digs-1)),pb,d)
            for x in range(digs):
                lx=L.at(pa*d*x)
                for y in range(digs):
                    ry=R.at(pb*d*y)
                    orig+=d
                    if skinny and max(x,y)==digs-1:
                        ok=al if x>y else ar if x<y else (al&ar)
                        idx=np.flatnonzero(ok).astype(np.uint32)
                        size=align(len(idx))
                        if not size: continue
                        if size<=skinny:
                            col.put(idx)
                            for ptr,out,rows in ((lx,smallL,pa),(ry,smallR,pb)):
                                gpu.run('skinny',((size+127)//128,rows),128,
                                        [ptr,out,col,len(idx),size,d])
                            gemm(smallL.at(),smallR.at(),size,x,y)
                            done+=size
                            continue
                    gemm(lx,ry,d,x,y)
                    done+=d
            c.sync()
            now=time.perf_counter()
            if now-last>40:
                print('progress middle',k,f'{it+1}/{len(packs)}',f'{now-init:.1f}s',
                      f'fraction={done/orig:.4f}',file=sys.stderr,flush=True)
                last=now
        answer=res.get((pa,pb),np.uint64)
    if np.any(answer[a:]) or np.any(answer[:,b:]):
        raise ArithmeticError('nonzero padding')
    ans=answer[:a,:b].copy()
    if int(ans.min())<1 or int(ans.max())>math.factorial(k):
        raise ArithmeticError('count magnitude')
    if not np.array_equal(ans[-b:],ans[-b:].T):
        raise ArithmeticError('reflection test')
    print('contracted digit columns',done,'of',orig,
          'bottom square symmetric',b,'elapsed',round(time.perf_counter()-init,3),flush=True)
    return ans

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--k',type=int,required=True)
    p.add_argument('--T',type=int)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--device',type=int,default=0)
    p.add_argument('--workspace',type=int,default=1200)
    p.add_argument('--tile',type=int,default=8192)
    p.add_argument('--capacity',type=int,default=49152)
    p.add_argument('--limit',type=float,default=25)
    p.add_argument('--compare',action='store_true')
    p.add_argument('--no-compact',action='store_true')
    p.add_argument('--test-compact',action='store_true',help='force compact products even at small sizes')
    o=p.parse_args()
    k=o.k
    if not (6<=k<=18 and k%2==0 and 0<o.capacity<=65536 and 0<o.tile<=65536):
        p.error('invalid dimensions')
    t=k//2
    cutoff=o.T or t-1
    if not (2<=cutoff<t):
        p.error('requires 2<=T<k/2')
    name=key(k,t,k,2*k,cutoff)
    o.out.mkdir(parents=True,exist_ok=True)
    path=o.out/(name+'.npy')
    block,=chunks(k,t,k,65535)
    B=np.sort(subsets(k-1,t-1))|(1<<(k-1))
    with Cuda(o.device) as c, IntegerMM() as mm:
        gpu=Engine(c,mm)
        read=lambda stem:Path(__file__).with_name(stem+'.cu').read_text(encoding='ascii')
        names=['expand','partner','active','skinny']
        gpu.fn.update(zip(names,c.load('\n'.join(map(read,['meet','bundle','middle'])),names)))
        groups=make_groups(gpu,k,t)
        ans=multiply(gpu,block,B,groups,o)
    if path.exists() or o.compare:
        if not np.array_equal(ans,np.load(path,mmap_mode='r')):
            raise ArithmeticError('table comparison failed')
        msg='identical'
    else:
        save_table(path,ans)
        msg='saved'
    print(name,*ans.shape,'range',ans.min(),ans.max(),
          'sum64',int(ans.sum(dtype=np.uint64)),msg,flush=True)

if __name__=='__main__':
    main()
