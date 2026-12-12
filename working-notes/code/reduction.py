"""Count successful consecutive reductions separately from insert.c."""
from concurrent.futures import ThreadPoolExecutor
import argparse
from pathlib import Path
import ctypes as ct
from math import factorial
import time,sys

def run(lib,n,threads):
    assert 1<=n<=19 and factorial(n+1)<1<<64
    cut=min(n-1,3 if n>=14 else (2 if n>=9 else 0))
    def chunk(id):
        h=(ct.c_uint64*(2*(n+1)))()
        if lib.reductions(n,id,cut,h):raise ValueError(n)
        return list(h)
    total=[0]*(2*(n+1))
    with ThreadPoolExecutor(max_workers=threads) as pool:
        for h in pool.map(chunk,range(n**cut)):
            total=[x+y for x,y in zip(total,h)]
    return total[:n+1],total[n+1:]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--first',type=int,default=1)
    p.add_argument('--last',type=int,default=15)
    p.add_argument('--threads',type=int,default=5)
    o=p.parse_args()
    lib=ct.CDLL(str(o.lib.resolve()))
    lib.reductions.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_uint64)]
    lib.reductions.restype=ct.c_int
    counts=dict(tuple(map(int,r.split())) for r in Path('data/counts.txt').read_text().splitlines())
    print('n type numbers_by_depth_0_to_n')
    old=None
    for n in range(o.first,o.last+1):
        start=time.perf_counter()
        h,e=run(lib,n,o.threads)
        assert sum(h)==counts[n] and sum(e)<=counts[n+1]
        if old is not None:assert h[1:]==old
        old=e
        print(n,'depth',*h)
        print(n,'children',*e,flush=True)
        print(n,'valid',sum(h),'seconds',round(time.perf_counter()-start,3),file=sys.stderr,flush=True)
if __name__=='__main__':main()
