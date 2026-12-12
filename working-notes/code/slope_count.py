"""CPU-only exact enumeration using inclusion-exclusion over ordinary values.

Compile slope_count.c as a 64-bit shared library first. The final answer
lies below 2^128, even if intermediate inclusion-exclusion sums do not.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
import itertools as it
import math
from pathlib import Path
import sys
import time
import numpy as np

def direct(n,u,v):
    return sum(len({u*x-v*i for i,x in enumerate(p)})==n
               for p in it.permutations(range(n)))

def count(lib,pool,threads,v,limits):
    orders={u:{} for u in limits}
    for u in limits:
        for n in range(u):orders[u][n]=math.factorial(n)
    def work(upper,func,*args,unit=1,extra=None):
        if upper%unit:raise ValueError("block size")
        cells=upper//unit
        step=max(1,(cells+threads*4-1)//(threads*4))*unit
        def call(i):
            rest=(extra[i//step].ctypes.data,) if extra is not None else ()
            func(*args[0],i,min(upper,i+step),*args[1],*rest)
        cuts=range(0,upper,step)
        list(pool.map(call,cuts))
        return len(cuts)
    prev=None
    for k in range(1,max((n+u-1)//u for u,n in limits.items())+1):
        # This array can appear with the larger or smaller class size.
        m=max(min(n,(k+1)*u-1) for u,n in limits.items() if (k-1)*u<n)
        if m>=32 or k>12 or math.factorial(m)//math.factorial(m-k)>=2**64:
            raise ArithmeticError("F or subset-sum bounds")
        start=time.perf_counter()
        size=1<<m
        base=np.empty(size//2,np.uint32)
        z=np.empty(size,np.uint64)
        work(size//2,lib.base_table,(v,k),(base.ctypes.data,))
        work(size,lib.expand_table,(k,),(base.ctypes.data,z.ctypes.data))
        del base
        b0=min(m,15)
        work(size,lib.first_bits,(b0,),(z.ctypes.data,),unit=1<<b0)
        for j in range(b0,m):
            work(size//2,lib.one_bit,(j,),(z.ctypes.data,))
        if not 0<int(z[-1])<=math.factorial(m)//math.factorial(m-k):
            raise ArithmeticError("Z_k total")
        for u,nmax in limits.items():
            for n in range(max(u,(k-1)*u+1),min(k*u,nmax)+1):
                if math.factorial(n)>=1<<128:raise ArithmeticError("result bound")
                r=n%u
                low=prev if r else z
                if len(low)<1<<n or len(z)<1<<n:raise ArithmeticError('length')
                blocks=np.zeros((threads*4,2),np.uint64)
                nblocks=work(1<<n,lib.sieve,(n,u-r,r),(low.ctypes.data,z.ctypes.data),extra=blocks)
                a=sum(int(x)+(int(y)<<64) for x,y in blocks[:nblocks])%(1<<128)
                if not 0<a<=math.factorial(n):raise ArithmeticError("answer range")
                orders[u][n]=a
        prev=z
        print(f'v={v} k={k} m={m} seconds={time.perf_counter()-start:.3f}',
              file=sys.stderr,flush=True)
    return orders

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--threads',type=int,default=8)
    p.add_argument('--last',type=int,default=24)
    o=p.parse_args()
    if not 8<=o.last<=27 or not 1<=o.threads<=64:
        p.error('use 8..27 terms and 1..64 threads')
    lib=c.CDLL(str(o.lib.resolve()))
    U,P=c.c_uint32,c.c_void_p
    for name,params in [('base_table',[U]*4+[P]),('expand_table',[U]*3+[P,P]),
                        ('first_bits',[U]*3+[P]),('one_bit',[U]*3+[P]),
                        ('sieve',[U]*5+[P,P,P])]:
        fn=getattr(lib,name)
        fn.argtypes=params
        fn.restype=None
    root=Path(__file__).resolve().parents[1]
    known={int(a):int(b) for a,b in (t.split() for t in
           (root/'data/direct24.txt').read_text(encoding='ascii').splitlines())}
    with ThreadPoolExecutor(max_workers=o.threads) as pool:
        for v,us in [(1,[2,3]),(2,[3,5]),(3,[4])]:
            result=count(lib,pool,o.threads,v,{u:min(o.last,18) if u==2 else o.last for u in us})
            for u,values in result.items():
                for n in range(max(values)+1):
                    a=values[n]
                    if n<=8 and a!=direct(n,u,v):raise ArithmeticError("brute comparison")
                    if u==2 and a!=known[n]:raise ArithmeticError("A322859 comparison")
                    print(u,v,n,a,flush=True)
if __name__=='__main__':main()
