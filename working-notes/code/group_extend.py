"""Exact counts of available columns in one successful group."""
import argparse
import ctypes as ct
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from math import perm
import time
import sys

def run(lib,k,workers,direct=False):
    assert 1<=k<=12 and perm(2*k,k)<2**64
    n=k+2
    def job(x):
        h=(ct.c_uint64*(n*n))()
        if lib.extension(k,*x,h,int(direct)):raise ValueError((k,x))
        return h
    res=[0]*(n*n)
    pairs=[(i,j) for i in range(2*k) for j in range(2*k)
           if j!=i and j!=i+1] if k>=3 else [(-1,-1)]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for h in pool.map(job,pairs):
            res=[a+b for a,b in zip(res,h)]
    assert not any(res[n-1::n])
    return [res[i:i+n-1] for i in range(0,n*n,n)]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--first',type=int,default=1)
    p.add_argument('--last',type=int,default=10)
    p.add_argument('--workers',type=int,default=8)
    p.add_argument('--direct',type=int,default=8)
    o=p.parse_args()
    lib=ct.CDLL(str(o.lib.resolve()))
    lib.extension.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_uint64),ct.c_int]
    lib.extension.restype=ct.c_int
    print('k i counts_by_available_0_to_k')
    for k in range(o.first,o.last+1):
        start=time.perf_counter()
        tab=run(lib,k,o.workers)
        if k<=o.direct:assert tab==run(lib,k,o.workers,True)
        assert tab==tab[::-1]
        assert len(set(sum(h) for h in tab))==1
        for i,h in enumerate(tab,-1):
            print(k,i,*h)
        print('k',k,'total',sum(tab[-1]),'direct',int(k<=o.direct),
              'seconds',round(time.perf_counter()-start,3),file=sys.stderr,flush=True)
        sys.stdout.flush()

if __name__=='__main__':main()
