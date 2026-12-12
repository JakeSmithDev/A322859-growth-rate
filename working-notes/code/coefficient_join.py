"""Recover F for every subset, then count by the parity decomposition.

No cut tables enter this calculation. --tables requests an extra entrywise
comparison with those tables after generating the new answers. The split
variant at width 36 needs about 192 GiB for the two large working arrays.
Use --first and --last to select the sizes to generate. File inputs are
coefficient.py with the same --block and --end; --group 16 18 indicates
that top 18 includes the coefficients for 16 and 17.
"""
from concurrent.futures import ThreadPoolExecutor
import argparse
import ctypes as ct
from hashlib import sha256
from math import comb,factorial
from pathlib import Path
import sys
import time
import numpy as np
from coefficient import batches,path,number

P=ct.c_void_p
I=ct.c_uint
S=ct.c_int
W=ct.c_uint64
def library(p):
    c=ct.CDLL(str(p.resolve()))
    c.ranks()
    c.expand_q.argtypes=[P,W,W,P,W,I,I,S,W]
    c.anchor.argtypes=[P,W,W]
    c.endpoints.argtypes=[P,P,W,W,W,S]
    c.local_subtract.argtypes=[P,W,W,W]
    c.subtract.argtypes=[P,W,W,W]
    c.extract.argtypes=[P,P,W,W,S,W,S,W,W]
    c.extract.restype=W
    c.check_cut.argtypes=[P,P,W,W,S]
    c.check_cut.restype=W
    c.pair_all.argtypes=[P,P,I,I,I,I,I,P,P,P]
    for f in (c.anchor,c.endpoints,c.local_subtract,c.subtract):
        f.restype=None
    return c

def fname(o,k):
    return o.out/f'F{k:02}w{min(o.end,2*k+1):02}{o.suffix}.npy'

def describe(o,k):
    lo,hi=o.group
    return (hi,lo) if lo<=k<=hi else (k,k)

def intervals(lo,hi,workers,unit=1):
    n=(hi-lo)//unit
    assert lo+n*unit==hi
    m=max(1,(n+workers*4-1)//(workers*4))*unit
    return [(i,min(i+m,hi)) for i in range(lo,hi,m)]

class Merge:
    def __init__(self,o,k,c,pool):
        self.o=o
        self.c=c
        self.pool=pool
        self.k=k
        self.w=min(2*k+1,o.end)
        self.high=1<<(self.w-1)
        self.split=self.w>=o.split
        if self.split and self.w<=o.block+1:raise ValueError('use a smaller block')
        self.top,self.bottom=describe(o,k)
        self.files=[]
        self.t0=time.perf_counter()
        self.pts=0
        width=min(2*self.top+1,o.end)
        for b in batches(self.top,width,self.bottom,o.block):
            i,lo,hi,z,low=b
            if z>self.w:break
            f=path(o.out,self.top,width,self.bottom,o.block,i)
            if not f.is_file():raise FileNotFoundError(f)
            self.files.append((b,f))
        assert self.files and self.files[-1][0][2]==self.high

    def distribute(self,lo,hi,unit,func,*args):
        items=intervals(lo,hi,self.o.threads,unit)
        def job(pair):
            a,b=pair
            return func(a,b,*args)
        return list(self.pool.map(job,items))

    def progress(self,name,*info):
        print('k',self.k,name,*info,'seconds',round(time.perf_counter()-self.t0,2),
              file=sys.stderr,flush=True)

    def unfold(self,arr,mode):
        def load(item):
            (i,a,b,z,low),f=item
            if self.split and (z==self.w)!=(mode>=0):return 0
            v=np.load(f,allow_pickle=False)
            if v.dtype!=np.uint64 or not v.flags.c_contiguous or v.ndim!=2 or len(v)!=self.top-low+1:
                raise ArithmeticError('coefficient input type')
            assert low<=self.k<=self.top
            if self.c.expand_q(arr.ctypes.data,a,b,v[self.k-low].ctypes.data,v.shape[1],
                               self.k,self.top,mode,self.high):
                raise ArithmeticError(('coefficient input dimensions',i))
            return v.shape[1]
        # Separate a few large sequential file reads from compute parallelism.
        with ThreadPoolExecutor(max_workers=min(6,self.o.threads)) as group:
            n=sum(group.map(load,self.files))
        if mode<=0:self.pts+=n
        self.progress('unfold',mode,n)

    def finish(self,val,dest,mode):
        h=val.ctypes.data
        n=len(val)
        block=min(n,1<<15)
        def local(a,b):
            self.c.local_subtract(h,a,b,block)
        def step(a,b,bit):
            self.c.subtract(h,a,b,bit)
        self.distribute(0,n,block,local)
        bit=block
        while bit<n:
            self.distribute(0,n//2,1,step,bit)
            bit*=2
        self.progress('transformed',mode)
        def copy(a,b):
            return self.c.extract(dest.ctypes.data,h,a,b,self.k,factorial(self.k),mode,
                                  self.high,len(dest))
        total=sum(self.distribute(0,n,1,copy))
        expect=comb(n.bit_length()-1,self.k-1 if mode<0 else self.k-2-mode)
        if total!=expect:raise ArithmeticError(('output range or number',mode,total,expect))
        self.progress('extracted',mode,total)
        return total

    def make(self,out):
        nout=comb(self.w-1,self.k-1)
        scratch=out.with_suffix('.tmp')
        counts=np.lib.format.open_memmap(scratch,mode='w+',dtype=np.uint64,shape=(nout,))
        large=np.zeros(self.high>>int(self.split),np.uint64)
        self.unfold(large,-1)
        total=0
        if self.split:
            for mode in (0,1):
                v=np.zeros(self.high>>2,np.uint64)
                self.unfold(v,mode)
                def ends(a,b):
                    self.c.endpoints(v.ctypes.data,large.ctypes.data,a,b,self.high,mode)
                self.distribute(0,len(v),1,ends)
                total+=self.finish(v,counts,mode)
                del v
        if self.pts!=number(self.w,self.top):
            raise ArithmeticError(('incorrect number of input masks',self.pts,self.w,self.top))
        def sub(a,b):
            self.c.anchor(large.ctypes.data,a,b)
        n=len(large)
        while n>1:
            self.distribute(n//2,n,1,sub)
            n//=2
        total+=self.finish(large,counts,-1)
        del large
        if total!=nout:raise ArithmeticError('total cardinality')
        counts.flush()
        del counts
        scratch.rename(out)

def side(o,k,c,pool):
    p=fname(o,k)
    if not p.is_file():
        merge=Merge(o,k,c,pool)
        merge.make(p)
    a=np.load(p,mmap_mode='r',allow_pickle=False)
    w=min(o.end,2*k+1)
    n=comb(w-1,k-1)
    if a.shape!=(n,) or a.dtype!=np.uint64 or a.min()==0 or int(a.max())>factorial(k):
        raise ArithmeticError('output size, storage or range')
    print('table',k,w,n,a.min(),a.max(),sha256(memoryview(a).cast('B')).hexdigest(),flush=True)
    return a

def check(c,pool,o,k,a):
    from combine_fast import Side,Lookup
    old=Side(Lookup(o.tables,k,2*k+int(k!=18),8 if k==18 else None))
    def part(pair):
        lo,hi=pair
        return c.check_cut(ct.byref(old),a.ctypes.data,lo,hi,k)
    ans=sum(pool.map(part,intervals(0,1<<(min(o.end,2*k+1)-1),o.threads)))
    if ans!=len(a):raise ArithmeticError(('cut comparison',ans,len(a)))
    print('all anchored entries matched',k,ans,flush=True)

def count(c,pool,o,n,a,b):
    k=(n+1)//2
    l=min(n,18)
    low=np.arange(1<<l,dtype=np.uint32)
    pop=np.bitwise_count(low)
    low=low[pop.argsort(kind='stable')]
    start=np.r_[0,np.bincount(pop,minlength=l+1).cumsum()].astype(np.uint32)
    r=np.empty((1<<(n-l),3),dtype=np.uint64)
    assert (1<<l)*factorial(k)*factorial(n-k)<2**128
    def pair(job):
        x,y=job
        ret=c.pair_all(a.ctypes.data,b.ctypes.data,n,k,l,x,y,
                       low.ctypes.data,start.ctypes.data,r.ctypes.data)
        if ret:raise ArithmeticError('zero factor')
    list(pool.map(pair,intervals(0,len(r),o.threads)))
    if sum(map(int,r[:,2]))!=comb(n,k):raise ArithmeticError('missing subsets')
    z=sum(map(int,r[:,0]))+(sum(map(int,r[:,1]))<<64)
    print('a',n,z,flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--lib',required=True,type=Path)
    p.add_argument('--tables',type=Path)
    p.add_argument('--block',type=int,default=25)
    p.add_argument('--end',type=int,default=36)
    p.add_argument('--first',type=int,default=1)
    p.add_argument('--last',type=int,default=18)
    p.add_argument('--split',type=int,default=36,help='split at this width and higher')
    p.add_argument('--threads',type=int,default=12)
    p.add_argument('--suffix',default='')
    p.add_argument('--group',type=int,nargs=2,default=(16,18))
    p.add_argument('--no-pair',action='store_true')
    o=p.parse_args()
    assert 1<=o.first<=o.last<=18 and 2*o.last-1<=o.end<=36
    c=library(o.lib)
    with ThreadPoolExecutor(max_workers=o.threads) as pool:
        prev=None
        if not o.no_pair and o.first==1:print('a 0 1\na 1 1',flush=True)
        if not o.no_pair and o.first>1 and fname(o,o.first-1).is_file():
            prev=np.load(fname(o,o.first-1),allow_pickle=False,mmap_mode='r')
        for k in range(o.first,o.last+1):
            a=side(o,k,c,pool)
            if o.tables and k>=4:check(c,pool,o,k,a)
            if not o.no_pair:
                if prev is not None:count(c,pool,o,2*k-1,a,prev)
                if 2*k<=o.end:count(c,pool,o,2*k,a,a)
            prev=a
    print('Completed all requested coefficient checks.')

if __name__=='__main__':main()
