"""Check selected table entries by independent nonnegative CPU sums.
Compile spot.c as a C11 shared library. Generation needs no CUDA tables.
The verification pass reads only the final tables and the generated text.
"""
import argparse
from pathlib import Path
import concurrent.futures as cf
import ctypes as ct
import math
import random
import numpy as np
from meet import subsets,default_T
from combine import Lookup

def cpu(lib,k,mask,threads):
    x=np.array([i for i in range(mask.bit_length()) if (mask>>i)&1],dtype=np.uint8)
    if len(x)!=k:raise ValueError('mask size')
    t=k//2
    q=subsets(k,t)
    def count(indices):
        return lib.check_orderings(x.ctypes.data,k,t,indices.ctypes.data,len(indices))
    with cf.ThreadPoolExecutor(max_workers=threads) as pool:
        result=sum(pool.map(count,np.array_split(q,min(len(q),threads*12))))
    if not 0<result<=math.factorial(k):
        raise ArithmeticError((mask,result))
    return result

def masks(k):
    width=2*k+(k!=18)
    T=8 if k==18 else default_T(k)
    rng=random.Random(322859+k)
    yield "consecutive",(1<<k)-1
    yield "spaced",sum(1<<(2*i) for i in range(k))
    for t in range(T,k//2+1):
        for cut in range(k,(width-k+t if t==T else k)+1):
            left=rng.sample(range(cut),t)
            if t==T:
                right=[cut]+rng.sample(range(cut+1,width-1),k-t-2)
            else:
                right=rng.sample(range(cut,width-1),k-t-1)
            yield f'{t}-{cut}',sum(1<<j for j in left+right+[width-1])

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lib',type=Path)
    p.add_argument('--first',type=int,default=12)
    p.add_argument('--last',type=int,default=18)
    p.add_argument('--threads',type=int,default=10)
    p.add_argument('--out',type=Path)
    p.add_argument('--verify',type=Path)
    a=p.parse_args()
    if a.verify:
        rows=[r.split() for r in a.verify.read_text(encoding='ascii').splitlines() if r.strip()]
        for k in range(a.first,a.last+1):
            selected=[r for r in rows if r[0]==str(k)]
            if not selected:raise ArithmeticError("missing size")
            g=Lookup(a.out,k,2*k+int(k!=18),8 if k==18 else None)
            v=g.values(np.array([int(r[2]) for r in selected],dtype=np.uint64))
            if list(map(int,v))!=[int(r[3]) for r in selected]:
                raise ArithmeticError((k,v,selected))
            print(k,len(v),'entries match',flush=True)
        return
    lib=ct.CDLL(str(a.lib.resolve()))
    lib.check_orderings.argtypes=[ct.c_void_p,ct.c_uint,ct.c_uint,ct.c_void_p,ct.c_uint]
    lib.check_orderings.restype=ct.c_uint64
    for k in range(a.first,a.last+1):
        for desc,mask in masks(k):
            f=cpu(lib,k,mask,a.threads)
            print(k,desc,mask,f,flush=True)

if __name__=='__main__':main()
