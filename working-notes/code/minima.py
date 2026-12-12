"""Scan stored half-set counts for the two least positive values.
For each of n up to 36 produce both the individual and product results.
"""
import argparse,itertools
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
from decimal import Decimal as D,getcontext
from math import comb,factorial
from pathlib import Path
import numpy as np
from combine_fast import Side,Lookup,U,P,library,verify
from extrema import counts
getcontext().prec=60

def scan(lib,s,t,n,workers):
    k=s.k
    l=min(n,18)
    mult=2-(n%2)
    low=np.arange(mult-1,1<<l,mult,dtype=np.uint32)
    pop=np.bitwise_count(low)
    low=low[pop.argsort(kind='stable')]
    p=np.r_[0,np.bincount(pop,minlength=l+1).cumsum()].astype(np.uint32)
    count=1<<(n-l)
    res=np.zeros((count,27),np.uint64)
    assert (1<<l)*factorial(k)*factorial(n-k)<2**128
    stride=max(1,count//(workers*24))
    def run(h):
        ret=lib.minima(ct.byref(s),ct.byref(t),n,l,h,min(h+stride,count),
                       low.ctypes.data,p.ctypes.data,res.ctypes.data)
        assert ret==0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(run,range(0,count,stride)))
    assert int(res[:,26].sum())*mult==comb(n,k)
    z=mult*(sum(map(int,res[:,24]))+(sum(map(int,res[:,25]))<<64))
    assert z==counts[n]
    if n<=10:
        def F(values):
            return sum(len({x-i for i,x in enumerate(a)})==len(values)
                       for a in itertools.permutations(values))
        full={}
        for v in itertools.combinations(range(n),k):
            mask=sum(1<<i for i in v)
            full[mask]=F(v),F([i for i in range(n) if i not in v])
    for j,kind in enumerate(['both','larger','smaller']):
        side=t if j==2 else s
        if mult==2 and j==2:continue
        arr=res[:,8*j:8*j+(16 if mult==2 and j==1 else 8)].reshape(-1,4)
        arr=arr[arr[:,2]>0]
        found=[]
        for _ in range(2):
            h=np.min(arr[:,1])
            sel=arr[arr[:,1]==h]
            lo=np.min(sel[:,0])
            sel=sel[sel[:,0]==lo]
            val=int(lo)+(int(h)<<64)
            mask=int(sel[:,3].min())
            freq=int(sel[:,2].sum())*(mult if j==0 else 1)
            arr=arr[(arr[:,1]!=h)|(arr[:,0]!=lo)]
            v=lib.check_one(ct.byref(side),mask)
            if j==0:v*=lib.check_one(ct.byref(t),mask^((1<<n)-1))
            assert v==val
            found.append((val,freq,mask))
        if n<=10:
            d={}
            for mask,(x,y) in full.items():
                v=(x*y,x,y)[j]
                if j==2:mask^=(1<<n)-1
                if j==0 and mult==2 and not mask&1:mask^=(1<<n)-1
                d.setdefault(v,[]).append(mask)
            assert sorted((q,len(ls),min(ls)) for q,ls in d.items())[:2]==found
        a,b=found
        gap=side.k*(D(b[0])/a[0]).ln()
        print(n,kind,side.k,z,*a,*b,f'{gap:.12f}',format(b[2],f'0{n}b')[::-1],flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--first',type=int,default=4)
    p.add_argument('--last',type=int,default=18)
    p.add_argument('--threads',type=int,default=12)
    a=p.parse_args()
    lib=library(a.lib)
    lib.minima.argtypes=[ct.POINTER(Side),ct.POINTER(Side),U,U,U,U,P,P,P]
    prev=None
    print('n kind k count_sum min number mask next number mask k_log(next/min) next_mask_in_value_order')
    for k in range(a.first,a.last+1):
        s=Side(Lookup(a.out,k,2*k+int(k!=18),8 if k==18 else None))
        verify(lib,s)
        for n,t in [(2*k-1,prev),(2*k,s)]:
            if t is not None:scan(lib,s,t,n,a.threads)
        prev=s
if __name__=='__main__':main()
