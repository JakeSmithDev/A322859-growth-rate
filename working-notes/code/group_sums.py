"""Exact sums of F and F^2 at every available width and alphabet size."""
import argparse
import concurrent.futures as cf
import ctypes as ct
import math
from pathlib import Path
import sys,time
import numpy as np
from combine_fast import Lookup,Side,U,P,library,verify

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--threads',type=int,default=12)
    o=p.parse_args()
    lib=library(o.lib)
    lib.sums_by_width.argtypes=[ct.POINTER(Side),U,U,P,P,P]
    print('Kind k n number_of_sets sum_F sum_F_squared')
    for k in range(4,19):
        start=time.perf_counter()
        n=2*k+int(k!=18)
        a=Side(Lookup(o.out,k,n,8 if k==18 else None))
        verify(lib,a)
        assert (1<<k)*math.factorial(k)**2<1<<128
        m=1<<(n-k)
        low=np.arange(1,1<<k,2,dtype=np.uint32)
        pop=np.bitwise_count(low)
        low=low[pop.argsort(kind='stable')]
        ptr=np.r_[0,np.bincount(pop,minlength=k+1).cumsum()].astype(np.uint32)
        io=np.zeros((m,5),np.uint64)
        step=max(1,m//(24*o.threads))
        def work(h):
            ret=lib.sums_by_width(ct.byref(a),h,min(h+step,m),
                                  low.ctypes.data,ptr.ctypes.data,io.ctypes.data)
            if ret:raise ArithmeticError('missing set')
        with cf.ThreadPoolExecutor(max_workers=o.threads) as pool:
            list(pool.map(work,range(0,m,step)))
        sums=[]
        for w in range(k,n+1):
            rows=io[0:1] if w==k else io[1<<(w-k-1):1<<(w-k)]
            v=[sum(map(int,r)) for r in rows.T]
            b=[v[0],v[1]+(v[2]<<64),v[3]+(v[4]<<64)]
            assert b[0]==math.comb(w-2,k-2)
            print('width',k,w,*b)
            sums.append(b)
            total=[sum((w-u+1)*x[j] for u,x in enumerate(sums,k)) for j in range(3)]
            assert total[0]==math.comb(w,k)
            print('all',k,w,*total,flush=True)
        del a
        print(k,round(time.perf_counter()-start,3),file=sys.stderr,flush=True)

if __name__=='__main__':main()
