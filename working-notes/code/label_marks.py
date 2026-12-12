"""Exact joint vacancy tests for both parities. Requires label_marks.c and NumPy."""
import argparse
import concurrent.futures as cf
import ctypes as ct
from itertools import combinations
from math import factorial,comb
from pathlib import Path
import sys
import time
import numpy as np
from label_pairs import selections

def solve(lib,n,threads):
    rows,tests,events=selections(n)
    k=n//2
    t=(k+1)//2
    assert 0<t<k and factorial(t)<2**16 and factorial(k)<2**32
    sets=np.array(list(combinations(range(n),k)),dtype=np.uint8)
    masks=(np.uint32(1)<<sets).sum(axis=1,dtype=np.uint32)
    assert np.all(masks+masks[::-1]==(1<<n)-1)
    splits=np.array([sum(1<<j for j in s) for s in combinations(range(k),t)],dtype=np.uint32)
    w=np.zeros(16,dtype=np.uint32)
    w[:len(tests)]=tests
    y=np.empty((len(sets),16),dtype=np.uint32)
    def task(i):
        x=sets[i:i+768]
        status=lib.label_marks(k,t,x.ctypes.data,len(x),splits.ctypes.data,len(splits),
                               w.ctypes.data,y[i:].ctypes.data)
        if status:raise ArithmeticError((n,i,status))
    with cf.ThreadPoolExecutor(max_workers=threads) as pool:
        list(pool.map(task,range(0,len(sets),768)))
    assert len(sets)==comb(n,k)
    assert np.all(y<=y[:,:1]) and y[:,0].min()>0 and y[:,0].max()<=factorial(k)
    assert np.all(y[:,len(tests):]==y[:,:1])
    # No overflow within a block of 4096 sets. Accumulate blocks using Python integers.
    assert 4096*factorial(k)**2<2**64
    ans=np.zeros((len(tests),len(tests)),dtype=object)
    z=y[:,:len(tests)].astype(np.uint64)
    for i in range(0,len(y),4096):
        ans+=(z[i:i+4096].T@z[::-1][i:i+4096]).astype(object)
    assert (ans==ans.T).all()
    print(n,*tests)
    for a in ans:print(*a)
    sys.stdout.flush()

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--lib',type=Path,required=True)
    cli.add_argument('--threads',type=int,default=10)
    cli.add_argument('--last',type=int,default=22)
    a=cli.parse_args()
    if not 4<=a.last<=22 or a.last%2 or not 1<=a.threads<=32:cli.error('invalid parameters')
    lib=ct.CDLL(str(a.lib.resolve()))
    U,V=ct.c_uint32,ct.c_void_p
    lib.label_marks.argtypes=[U,U,V,U,V,U,V,V]
    lib.label_marks.restype=ct.c_int
    for n in range(4,a.last+1,2):
        start=time.monotonic()
        solve(lib,n,a.threads)
        print(n,'seconds',round(time.monotonic()-start,4),file=sys.stderr,flush=True)

if __name__=='__main__':main()
