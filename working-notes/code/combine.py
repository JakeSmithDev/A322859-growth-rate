"""Combine independently generated cut tables into exact counts a(n).

NumPy >=2.0. Products are split into base-2^20 limbs before any reduction.
The final additions use unbounded Python integers.
"""
import argparse
from pathlib import Path
import math
import time
import sys
import numpy as np
from meet import tables,key,default_T

def ctz(v):
    return np.bitwise_count((v&-v)-np.uint64(1))

def rev64(v):
    for q,mask in [(1,0x5555555555555555),(2,0x3333333333333333),
                   (4,0x0f0f0f0f0f0f0f0f),(8,0x00ff00ff00ff00ff),
                   (16,0x0000ffff0000ffff),(32,0x00000000ffffffff)]:
        w=np.uint64(mask)
        v=((v&w)<<q)|((v>>q)&w)
    return v

class Lookup:
    def __init__(self,where,k,w=None,T=None):
        self.k=k
        self.w=w or 2*k+1
        self.T=T or default_T(k)
        self.data={}
        for t,c,A,B in tables(k,self.T,self.w):
            path=Path(where)/(key(k,t,c,self.w,self.T)+'.npy')
            v=np.load(path,allow_pickle=False,mmap_mode='r')
            if v.shape!=(len(A),len(B)) or v.dtype!=np.uint64:
                raise ValueError(f'bad shape or type: {path}')
            self.data[t,c]=A,B,v
    def values(self,m):
        k,w,T=self.k,self.w,self.T
        # Put the farthest chosen card at w-1, reflecting first if necessary.
        l=m>>ctz(m)
        rev=rev64(l)>>(64-w)
        fwd=m<<ctz(rev64(m)>>(64-w))
        lowmask=(1<<k)-1
        s=np.where(np.bitwise_count(fwd&lowmask)>k//2,rev,fwd)
        t0=np.bitwise_count(s&lowmask)
        if np.any(t0>k//2):
            raise ArithmeticError("failed to orient subset")
        x=s.copy()
        for _ in range(T):
            x&=x-1
        cut=np.where(t0<=T,ctz(x),k)
        t=np.maximum(T,t0)
        left=(rev64(s)>>(64-cut)).astype(np.uint32)
        right=(s>>cut).astype(np.uint32)
        ans=np.zeros(len(m),np.uint64)
        for (a,c),(A,B,v) in self.data.items():
            where=np.flatnonzero((t==a)&(cut==c))
            if not len(where):
                continue
            x=left[where]
            y=right[where]
            i=A.searchsorted(x)
            j=B.searchsorted(y)
            if not (np.array_equal(A[i],x) and np.array_equal(B[j],y)):
                raise ArithmeticError("missing table entry")
            ans[where]=v[i,j]
        if not ans.all():
            raise ArithmeticError("missing count")
        return ans

def chunks(n,k):
    # Generate popcount-k sets by arbitrary high and low pieces.
    width=min(n,16)
    lo=np.arange(1<<width,dtype=np.uint64)
    hi=np.arange(1<<(n-width),dtype=np.uint64)
    for i in range(max(0,k-n+width),min(k,width)+1):
        a=lo[np.bitwise_count(lo)==i]
        b=hi[np.bitwise_count(hi)==k-i]<<width
        if not len(a):
            continue
        step=(1<<19)//len(a)
        for start in range(0,len(b),step):
            yield (b[start:start+step,None]|a).ravel()

def dot(x,y):
    if len(x)>(1<<19):
        raise ValueError('block too long')
    # Each sum contains at most 2^19 products below 2^40.
    z=0
    for a in range(0,int(x.max()).bit_length(),20):
        low=(x>>a)&((1<<20)-1)
        for b in range(0,int(y.max()).bit_length(),20):
            z+=int(np.dot(low,(y>>b)&((1<<20)-1)))<<(a+b)
    return z

def count(n,A,B):
    total=seen=0
    for m in chunks(n,(n+1)//2):
        # For even n, complementary subsets make equal contributions.
        # Count just those containing bit 0, and double at the end.
        if n%2==0:
            m=m[(m&1)!=0]
            if not len(m):
                continue
        x=A.values(m)
        y=B.values(((1<<n)-1)^m)
        total+=dot(x,y)
        seen+=len(m)
    mult=2 if n%2==0 else 1
    if seen*mult!=math.comb(n,(n+1)//2):
        raise ArithmeticError('unexpected number of subsets')
    return total*mult

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--first',type=int,default=10)
    p.add_argument('--last',type=int,default=13)
    p.add_argument('--T',type=int)
    p.add_argument('--T-last',type=int,help='override the cutoff for the last k only')
    p.add_argument('--end-even',action='store_true')
    p.add_argument('--skip-even',action='store_true')
    opts=p.parse_args()
    prev=None
    for k in range(opts.first,opts.last+1):
        threshold=opts.T_last if k==opts.last and opts.T_last else opts.T
        cur=Lookup(opts.out,k,2*k+int(not(opts.end_even and k==opts.last)),threshold)
        for n in range(2*k-1,2*k+1):
            if (n%2 and prev is None) or (not n%2 and opts.skip_even):
                continue
            start=time.perf_counter()
            value=count(n,cur,prev if n%2 else cur)
            print(n,value,flush=True)
            print(f'n={n} seconds={time.perf_counter()-start:.3f}',file=sys.stderr,flush=True)
        prev=cur
if __name__=='__main__':
    main()
