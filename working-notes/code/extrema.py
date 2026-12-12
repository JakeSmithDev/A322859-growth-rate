"""Extrema and gaps of individual summands, using the existing F tables."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
from decimal import Decimal as D,getcontext
import itertools
from math import comb,factorial
from pathlib import Path
import numpy as np
from combine_fast import Side,Lookup,U,P,library,verify

getcontext().prec=60
DATA=Path(__file__).resolve().parents[1]/'data'
counts=dict(tuple(map(int,line.split())) for line in (DATA/'counts.txt').read_text().splitlines())

def scan(lib,s,t,n,workers):
    k=s.k
    l=min(n,18)
    mult=2-(n%2)
    low=np.arange(mult-1,1<<l,mult,dtype=np.uint32)
    pop=np.bitwise_count(low)
    low=low[pop.argsort(kind='stable')]
    p=np.r_[0,np.bincount(pop,minlength=l+1).cumsum()].astype(np.uint32)
    count=1<<(n-l)
    res=np.zeros((count,16),np.uint64)
    assert (1<<l)*factorial(k)*factorial(n-k)<2**128
    stride=max(1,count//(workers*24))
    def run(h):
        ret=lib.extrema(ct.byref(s),ct.byref(t),n,l,h,min(h+stride,count),
                         low.ctypes.data,p.ctypes.data,res.ctypes.data)
        assert ret==0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(run,range(0,count,stride)))
    assert int(res[:,14].sum())*mult==comb(n,k) and res[:,15].sum()==1
    assert mult*(sum(map(int,res[:,12]))+(sum(map(int,res[:,13]))<<64))==counts[n]
    records=np.concatenate([res[:,0:4],res[:,4:8]])
    mins=res[:,8:12]
    def get(r,f):
        r=r[r[:,2]>0]
        h=f(r[:,1])
        sel=r[r[:,1]==h]
        x=f(sel[:,0])
        sel=sel[sel[:,0]==x]
        val=int(x)+(int(h)<<64)
        c=int(sel[:,2].sum())*mult
        mask=int(sel[:,3].min())
        assert val==lib.check_one(ct.byref(s),mask)*lib.check_one(ct.byref(t),mask^((1<<n)-1))
        return (val,c,mask),r[(r[:,0]!=x)|(r[:,1]!=h)]
    top,rest=get(records,np.max)
    second,_=get(rest,np.max)
    bottom,_=get(mins,np.min)
    if n<=10:
        def F(values):
            return sum(len({x-i for i,x in enumerate(a)})==len(values)
                       for a in itertools.permutations(values))
        d={}
        for v in itertools.combinations(range(n),k):
            mask=sum(1<<i for i in v)
            if mult==2 and not(mask&1): continue
            xy=F(v)*F([i for i in range(n) if i not in v])
            d.setdefault(xy,[]).append(mask)
        ex=sorted(((val,len(tab)*mult,min(tab)) for val,tab in d.items()),reverse=True)
        assert (top,second,bottom)==(ex[0],ex[1],ex[-1])
    return top,second,bottom

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--first',type=int,default=4)
    p.add_argument('--last',type=int,default=18)
    p.add_argument('--threads',type=int,default=12)
    a=p.parse_args()
    lib=library(a.lib)
    lib.extrema.argtypes=[ct.POINTER(Side),ct.POINTER(Side),U,U,U,U,P,P,P]
    prev=None
    print('n max count mask next count mask min count mask kln(max/next) max/alternating next_mask_in_value_order')
    for k in range(a.first,a.last+1):
        side=Side(Lookup(a.out,k,2*k+int(k!=18),8 if k==18 else None))
        verify(lib,side)
        for n,U2 in [(2*k-1,prev),(2*k,side)]:
            if U2 is None:continue
            x,y,z=scan(lib,side,U2,n,a.threads)
            gap=k*(D(x[0])/y[0]).ln()
            alt=D(x[0])/(counts[k]*counts[n-k])
            print(n,*x,*y,*z,f'{gap:.12f}',f'{alt:.12f}',format(y[2],f'0{n}b')[::-1],flush=True)
        prev=side

if __name__=='__main__':main()
