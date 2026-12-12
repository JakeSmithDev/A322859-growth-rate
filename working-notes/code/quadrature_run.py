"""Compute exact integer outputs for the quadrature certificate.

Use the verifier quadrature_check.py to apply the rational weights,
the tail estimates and the roundoff allowances.
"""
import ctypes as ct
from time import perf_counter
import concurrent.futures as cf
import argparse
import numpy as np
from pathlib import Path
from fractions import Fraction as F
from quadrature_grid import Grid,samples,unpack,reference,score_ids,ONE,BITS
from certify import require,decimal

def new(count):
    return np.zeros(2*count,dtype=np.uint64)
def integers(block):
    raw=block.tobytes()
    return [int.from_bytes(raw[i:i+16],byteorder='little',signed=True)
            for i in range(0,len(raw),16)]
def params(vectors):
    return [v.ctypes.data for v in vectors]
def setup(lib):
    require(lib.fractional_bits()==BITS,'scale mismatch')
    for name,k,p in [('local_terms',3,6),('pair_terms_int',3,6),
                     ('tau_integrands',1,5),('tau_terms',1,6)]:
        fn=getattr(lib,name)
        fn.argtypes=[ct.c_int]*k+[ct.c_void_p]*p
        fn.restype=None
def calculate(g,lib,threads,mode):
    n=g.n
    args=[g.g,g.S,g.G,g.J,g.U]
    out=new(8*n)
    assert all(a.flags['C_CONTIGUOUS'] and a.dtype==np.int64 for a in args)
    def tasks(fn,k):
        intervals=[(a,a+1) for a in reversed(range(k))]
        def work(a):
            fn(n,*a,*params(args+[out]))
        with cf.ThreadPoolExecutor(max_workers=threads) as pool:
            list(pool.map(work,intervals))
    if 'T' in mode:
        tau=new(5*n)
        lib.tau_integrands(n,*params([g.g,g.S,g.G,g.U,tau]))
        vec=integers(tau)
        require(max(map(abs,vec))<27*ONE,'tau bound')
        tau=np.array(vec,dtype=np.int64)
        lib.tau_terms(n,*params([g.S,g.G,g.J,g.U,tau,out[8:10]]))
    if 'L' in mode:tasks(lib.local_terms,n)
    if 'P' in mode:tasks(lib.pair_terms_int,n//2)
    vals=integers(out)
    return [sum(vals[i::8]) for i in range(8)]

def values(m,terms):
    return [F(x,24*ONE*(2*m)**d) for x,d in zip(terms,[1,2,2,3,2,4,3,2],strict=True)]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--threads',type=int,default=12)
    p.add_argument('--sizes',type=int,nargs='+',default=[4,8,12,16,24,48,72])
    p.add_argument('--mode',choices=['L','T','P','LTP','LP'],default='LTP')
    o=p.parse_args()
    lib=ct.CDLL(str(o.lib.resolve()))
    setup(lib)
    src=samples()
    print('mode',o.mode,'scale 2^',BITS,'threads',o.threads,flush=True)
    for m in o.sizes:
        start=perf_counter()
        grid=Grid(m,*src)
        mid=perf_counter()
        terms=calculate(grid,lib,o.threads,o.mode)
        end=perf_counter()
        result=values(m,terms)
        if o.mode=='LTP' and m<=24:
            check=reference(*unpack(grid),score_ids(m))
            require(max(abs(check-np.array(list(map(float,result)))))<1e-11,'reference comparison')
            print('reference check passed',m)
        print('m',m,'seconds mesh %.3f contractions %.3f'%(mid-start,end-mid),
              'sum',decimal(sum(result),17),flush=True)
        print(m,*terms,flush=True)
        del grid
if __name__=='__main__':main()
