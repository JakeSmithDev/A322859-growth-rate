"""Enumerate sizes, recording the insertion count by whether deletion works."""
from concurrent.futures import ThreadPoolExecutor
import argparse
from pathlib import Path
import ctypes as ct
from math import factorial
import time,sys

def run(lib,n,threads):
    assert 1<=n<=19 and factorial(n)<1<<64
    cut=min(n-1,3 if n>=14 else (2 if n>=10 else 0))
    def chunk(id):
        h=(ct.c_uint64*(2*(n+2)))()
        p=(ct.c_uint32*(2*n))()
        if lib.insertions(n,id,cut,h,p):raise ValueError(n)
        return list(h),list(p)
    lo=n+2
    hi=-1
    total=[0]*(2*(n+2))
    with ThreadPoolExecutor(max_workers=threads) as pool:
        for h,p in pool.map(chunk,range(n**cut)):
            if not any(h):continue
            total=[x+y for x,y in zip(total,h)]
            s=[i%(n+2) for i,t in enumerate(h) if t]
            if min(s)<lo:lo,u=min(s),p[:n]
            if max(s)>hi:hi,v=max(s),p[n:]
    return total,lo,u,hi,v

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--first',type=int,default=1)
    p.add_argument('--last',type=int,default=14)
    p.add_argument('--threads',type=int,default=8)
    o=p.parse_args()
    lib=ct.CDLL(str(o.lib.resolve()))
    lib.insertions.argtypes=[ct.c_int,ct.c_uint,ct.c_int,
                         ct.POINTER(ct.c_uint64),ct.POINTER(ct.c_uint32)]
    lib.insertions.restype=ct.c_int
    counts=dict(tuple(map(int,r.split())) for r in Path('data/counts.txt').read_text().splitlines())
    print('n type entries')
    prev=None
    for n in range(o.first,o.last+1):
        start=time.perf_counter()
        h,x,a,y,b=run(lib,n,o.threads)
        assert sum(h)==counts[n]
        for v,j in [(a,x),(b,y)]:
            assert sorted(v)==list(range(n))
            s={2*q-r for r,q in enumerate(v)}
            assert len(s)==n
            assert int(n not in s)+sum(2*n-r not in s and 2*q-n not in s
                                         for r,q in enumerate(v))==j
        if prev is not None:assert sum(h[n+2:])==prev
        prev=sum((i%(n+2))*t for i,t in enumerate(h))
        print(n,'irreducible',*h[:n+2])
        print(n,'reducible',*h[n+2:])
        print(n,'min',x,*a)
        print(n,'max',y,*b,flush=True)
        print(n,'valid',sum(h),'extremes',x,y,'seconds',round(time.perf_counter()-start,3),
              file=sys.stderr,flush=True)

if __name__=='__main__':main()
