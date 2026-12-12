"""Exact label histograms for a single parity. Requires label_hist.c and NumPy."""
import argparse
import concurrent.futures as cf
import ctypes as ct
import math
from pathlib import Path
import sys
import time
import numpy as np


def prefixes(n):
    return [(a,b) for a in range(n) for b in range(n) if b!=a and b!=a+1]


def build(lib,k,threads,counts):
    """Weights indexed by complement masks. Each worker owns a complete array."""
    w=2*k
    p=prefixes(w)
    assert math.factorial(k)<2**32
    def task(t):
        table=np.zeros(1<<w,dtype=np.uint32)
        for a,b in p[t::threads]:
            status=lib.build_weights(k,a,b,table.ctypes.data)
            if status:raise ArithmeticError(('build_weights',k,a,b,status))
        return table
    with cf.ThreadPoolExecutor(max_workers=threads) as pool:
        parts=list(pool.map(task,range(threads)))
    table=parts[0]
    for other in parts[1:]:
        table+=other
    assert table.max()<=math.factorial(k)
    assert np.count_nonzero(table)==math.comb(w,k)
    # Sum in Python integers. Each individual product is below 2^64.
    total=sum((table.astype(np.uint64)*table[::-1]).tolist())
    assert total==counts[w],(w,total,counts[w])
    return table


def compute(lib,n,weights,threads,counts):
    m=n//2
    assert math.factorial(n-2)<2**64
    def task(pair):
        a,b=pair
        out=np.zeros((4,1<<m),dtype=np.uint64)
        status=lib.label_hist(n,a,b,weights.ctypes.data,out.ctypes.data)
        if status:raise ArithmeticError(('label_hist',n,a,b,status))
        return out
    # Every bin within a task counts full permutations fixing two values.
    # Use arbitrary precision after leaving the fixed prefix.
    out=np.zeros((4,1<<m),dtype=object)
    with cf.ThreadPoolExecutor(max_workers=threads) as pool:
        for part in pool.map(task,prefixes(n)):
            out+=part.astype(object)
    for j,h in enumerate(out):
        assert sum(h)==counts[n], (n,j,sum(h),counts[n])
        print(n,j,*h,flush=True)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--threads',type=int,default=10)
    p.add_argument('--first',type=int,default=4)
    p.add_argument('--last',type=int,default=22)
    p.add_argument('--counts',type=Path,default=Path('data/direct24.txt'))
    o=p.parse_args()
    if not 4<=o.first<=o.last<=22:p.error('require 4 <= first <= last <= 22')
    if not 1<=o.threads<=32:p.error('threads outside [1,32]')
    counts=dict(tuple(map(int,line.split())) for line in o.counts.read_text().splitlines() if line.strip())
    lib=ct.CDLL(str(o.lib.resolve()))
    lib.build_weights.argtypes=[ct.c_uint32]*3+[ct.c_void_p]
    lib.build_weights.restype=ct.c_int
    lib.label_hist.argtypes=[ct.c_uint32]*3+[ct.c_void_p]*2
    lib.label_hist.restype=ct.c_int
    for k in range((o.first+1)//2,(o.last+1)//2+1):
        t=time.monotonic()
        weights=build(lib,k,o.threads,counts)
        print('weights',k,'seconds',round(time.monotonic()-t,2),file=sys.stderr,flush=True)
        for n in (2*k-1,2*k):
            if not o.first<=n<=o.last:continue
            t=time.monotonic()
            compute(lib,n,weights,o.threads,counts)
            print('labels',n,'seconds',round(time.monotonic()-t,2),file=sys.stderr,flush=True)


if __name__=='__main__':main()
