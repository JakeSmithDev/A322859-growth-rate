"""Faster independent recombination, via a small optional C shared library."""
import argparse
import concurrent.futures as cf
import ctypes as ct
import math
from pathlib import Path
import sys
import time
import numpy as np
from combine import Lookup
from meet import default_T

U=ct.c_uint32
Q=ct.c_uint64
P=ct.c_void_p

class Table(ct.Structure):
    _fields_=[('at',P),('nrows',U),('ncols',U)]

class Side(ct.Structure):
    _fields_=[('k',U),('width',U),('T',U),('pad',U),('tab',(Table*32)*10)]
    def __init__(self,v):
        super().__init__()
        self.ref=v
        self.k,self.width,self.T=v.k,v.w,v.T
        for (t,c),(A,B,values) in v.data.items():
            if not values.flags.c_contiguous or c>=28 or v.w-c>=28:
                raise ValueError("unsupported table")
            self.tab[t][c]=Table(values.ctypes.data,len(A),len(B))

def library(path):
    lib=ct.CDLL(str(Path(path).resolve()))
    lib.combine_sets.argtypes=[ct.POINTER(Side),ct.POINTER(Side),U,U,U,U,P,P,P]
    lib.check_one.argtypes=[ct.POINTER(Side),Q]
    lib.check_one.restype=Q
    lib.build_ranks()
    return lib

def verify(lib,side,seed=42):
    k=side.k
    rng=np.random.default_rng(seed+k)
    masks=np.array([sum(1<<int(i) for i in rng.choice(side.width,k,replace=False))
                    for _ in range(1600)],np.uint64)
    expected=side.ref.values(masks)
    results=np.array([lib.check_one(ct.byref(side),int(m)) for m in masks],np.uint64)
    if not np.array_equal(results,expected):
        pos=np.flatnonzero(results!=expected)[0]
        raise ArithmeticError((k,masks[pos],expected[pos],results[pos]))

def fastcount(lib,n,a,b,threads):
    lowbits=min(n,18)
    m=1<<(n-lowbits)
    odd=n%2
    low=np.arange(0 if odd else 1,1<<lowbits,1 if odd else 2,dtype=np.uint32)
    pop=np.bitwise_count(low)
    low=low[pop.argsort()]
    start=np.r_[0,np.bincount(pop,minlength=lowbits+1).cumsum()].astype(np.uint32)
    if not (a.k+b.k==n and a.k<=18 and b.k<=18 and
            (1<<lowbits)*math.factorial(a.k)*math.factorial(b.k)<2**128):
        raise ArithmeticError("128-bit accumulation was not certified")
    results=np.zeros((m,2),dtype=np.uint64)
    step=max(1,m//(threads*24))
    def block(i):
        ok=lib.combine_sets(ct.byref(a),ct.byref(b),n,lowbits,i,min(i+step,m),
                            low.ctypes.data,start.ctypes.data,results.ctypes.data)
        if ok:
            raise ArithmeticError("missing mask")
    with cf.ThreadPoolExecutor(max_workers=threads) as pool:
        list(pool.map(block,range(0,m,step)))
    total=sum(map(int,results[:,0]))+(sum(map(int,results[:,1]))<<64)
    return total if odd else 2*total

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--threads',type=int,default=12)
    p.add_argument('--first',type=int,default=4)
    p.add_argument('--last',type=int,default=15)
    p.add_argument('--T',type=int)
    p.add_argument('--T-last',type=int,help='override the cutoff for the last k only')
    p.add_argument('--end-even',action='store_true')
    p.add_argument('--start-n',type=int,default=0)
    args=p.parse_args()
    lib=library(args.lib)
    prev=None
    for k in range(args.first,args.last+1):
        threshold=args.T_last if k==args.last and args.T_last else args.T
        cur=Side(Lookup(args.out,k,2*k+int(not(args.end_even and k==args.last)),threshold))
        verify(lib,cur)
        for n in [2*k-1,2*k]:
            if (n%2 and prev is None) or n<args.start_n:
                continue
            start=time.perf_counter()
            print(n,fastcount(lib,n,cur,prev if n%2 else cur,args.threads),flush=True)
            print(f'n={n} s={time.perf_counter()-start:.4f}',file=sys.stderr,flush=True)
        prev=cur
if __name__=='__main__':
    main()
