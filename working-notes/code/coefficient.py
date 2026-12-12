"""Generate exact subtractions over slot masks for every allowed value set.

Run before coefficient_join.py. The two steps only exchange integer NumPy
files. A single device with --mod 1 runs all parts. For two devices use
--mod 2 with one --offset per device. Existing parts are read and hashed.
"""
import argparse
from hashlib import sha256
from math import comb,factorial
from pathlib import Path
import sys
import time
import numpy as np
from cuda_driver import Cuda

def reversal(z):
    x=z
    for j,m in [(1,0x5555555555555555),(2,0x3333333333333333),(4,0x0f0f0f0f0f0f0f0f)]:
        x=((x&np.uint64(m))<<j)|((x>>j)&np.uint64(m))
    x=x.byteswap()
    h=np.frexp(z.astype(np.float64))[1]
    return x>>(64-h).astype(np.uint64)

def masks(lo,hi,k):
    items=[]
    for start in range(lo,hi,1<<20):
        x=2*np.arange(start,min(hi,start+(1<<20)),dtype=np.uint64)+1
        x=x[np.bitwise_count(x)<=k]
        items.append(x[x<=reversal(x)])
    return np.concatenate(items)

def number(w,k):
    allsets=sum(comb(w-1,j) for j in range(k))
    pal=1
    for z in range(2,w+1):
        for mid in range(1+z%2):
            pal+=sum(comb((z-2)//2,j) for j in range((k-2-mid)//2+1))
    assert (allsets+pal)%2==0
    return (allsets+pal)//2

def code(k,w,low):
    assert 1<=low<=k<=w<=37
    head=f'#define K {k}\n#define WID {w}\n#define LOW {low}\n'
    b=[1]+[0]*k
    labels=[]
    cut=[0]*(k+1)
    for i in range(w+k-1):
        d=((w-1-i//2 if i&1 else i//2-(k-1)) if i<2*k-2 else i-2*k+2)
        labels.append(d)
        m=min(w,k+d)-max(d,0)
        for j in range(k,0,-1):
            b[j]+=m*b[j-1]
            # e_j <= sum(c)^j / j!, with sum(c) <= k^2.
            if min(b[j],k**(2*j)//factorial(j))<2**32:
                assert cut[j]==i
                cut[j]+=1
    assert sorted(labels)==list(range(1-k,w))
    head+='#define SMALL(i,j) ('+' || '.join(f'((j)=={j} && (i)<{cut[j]})' for j in range(1,k+1))+')\n'
    return head+Path(__file__).with_suffix('.cu').read_text(encoding='ascii')

def path(root,k,w,bottom,block,i):
    return root/f'Q{k:02}w{w:02}l{bottom:02}b{block:02}-{i:05}.npy'

def batches(k,w,bottom,block):
    step=1<<block
    for i,lo in enumerate(range(0,1<<(w-1),step)):
        hi=min(lo+step,1<<(w-1))
        width=(hi-1).bit_length()+1
        low=max(bottom,width//2)
        assert low<=k
        yield i,lo,hi,width,low

def generate(c,f,sets,k,low):
    lanes=1<<(k-1)
    cap=1<<max(10,min(18,31-k))
    assert lanes*cap<2**32
    val=np.empty((k-low+1,len(sets)),dtype=np.uint64)
    if not len(sets):return val
    with c.upload(sets) as masks,c.buf(cap*8*len(val)) as out:
        for a in range(0,len(sets),cap):
            n=min(cap,len(sets)-a)
            out.clear(n*8*len(val))
            c.launch(f,((n*lanes+127)//128),128,[masks.at(8*a),out,n])
            val[:,a:a+n]=out.get((len(val),n),np.uint64)
    if int(sets[0])==1:
        assert (val[:,0]==1).all()
        if len(sets)>1 and sets[1]==3:
            assert np.array_equal(val[:,1],np.arange(low+1,k+2))
    return val

def run(c,k,w,bottom,o):
    print('K',k,'width',w,'bottom',bottom,'block',o.block,'representatives',number(w,k),
          'slot summands',number(w,k)<<(k-1),flush=True)
    kernels={}
    total=0
    check=not (o.mod!=1 or o.first_part or o.last_part is not None or o.sample)
    for i,lo,hi,z,low in batches(k,w,bottom,o.block):
        if i.bit_count()%o.mod!=o.offset or i<o.first_part or (o.last_part is not None and i>o.last_part):
            continue
        p=path(o.out,k,w,bottom,o.block,i)
        t=time.perf_counter()
        if p.exists() and not o.sample:
            v=np.load(p,mmap_mode='r',allow_pickle=False)
            assert v.dtype==np.uint64 and v.ndim==2 and len(v)==k-low+1
            mode='read'
        else:
            sel=masks(lo,min(hi,lo+4*o.sample) if o.sample else hi,k)
            if o.sample:sel=sel[:o.sample]
            if z not in kernels:
                kernels[z],=c.load(code(k,z,low),['coefficient'])
            v=generate(c,kernels[z],sel,k,low)
            mode='sample' if o.sample else 'wrote'
            if not o.sample:
                temp=p.with_suffix(f'.{o.device}.tmp')
                with temp.open('wb') as handle:np.save(handle,v,allow_pickle=False)
                temp.rename(p)
        n=v.shape[1]
        total+=n
        h=sha256(v.tobytes(order='C')).hexdigest()
        dt=time.perf_counter()-t
        print(mode,i,z,low,k,n,h,'seconds',round(dt,4),flush=True)
        del v
    if check and total!=number(w,k):raise ArithmeticError('incorrect number of sets')
    print('completed K',k,'rows',total,flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--device',type=int,default=0)
    p.add_argument('--first',type=int,default=1)
    p.add_argument('--last',type=int,default=15)
    p.add_argument('--end',type=int,default=36)
    p.add_argument('--bottom',type=int,help='additional lower coefficients in a single run')
    p.add_argument('--block',type=int,default=25)
    p.add_argument('--mod',type=int,default=1)
    p.add_argument('--offset',type=int,default=0)
    p.add_argument('--first-part',type=int,default=0)
    p.add_argument('--last-part',type=int)
    p.add_argument('--sample',type=int,default=0)
    o=p.parse_args()
    if not (1<=o.first<=o.last<=18 and 2*o.last-1<=o.end<=37 and
            0<=o.offset<o.mod and o.last<=o.block<=26 and
            (o.bottom is None or 1<=o.bottom<=o.first==o.last)):p.error('inconsistent settings')
    o.out.mkdir(exist_ok=True,parents=True)
    with Cuda(o.device) as c:
        for k in range(o.first,o.last+1):
            run(c,k,min(2*k+1,o.end),o.bottom or k,o)

if __name__=='__main__':main()
