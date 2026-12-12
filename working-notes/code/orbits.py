"""Re-enumerate all complementary pairs from the saved tables, checking
every duplicate reflection.  Compile orbits.c as a C11 shared library.
"""
from pathlib import Path
import argparse
import ctypes as ct
import concurrent.futures as cf
import math
import numpy as np

W=ct.c_uint64
U=ct.c_uint32
P=ct.c_void_p
class Part(ct.Structure):
    _fields_=[('p',P),('rows',U),('cols',U)]

class Board(ct.Structure):
    _fields_=[('k',U),('w',U),('T',U),('_',U),('pieces',(Part*27)*10)]
    def __init__(self,k,path):
        super().__init__()
        self.k=k
        self.w=2*k+(k<18)
        self.T=max(2,(k-3)//2) if k<18 else 8
        self.items={}
        for t in range(self.T,k//2+1):
            for c in range(k, self.w-k+t+1 if t==self.T else k+1):
                name=f'k{k:02}-n{self.w:02}-T{self.T:02}-a{t:02}-c{c:02}.npy'
                a=np.load(path/name,mmap_mode='r',allow_pickle=False)
                both=int(t==self.T)
                expect=(math.comb(c,t),math.comb(self.w-1-c-both,k-t-1-both))
                if (a.shape!=expect or a.dtype!=np.uint64 or
                        not a.flags.c_contiguous):
                    raise ArithmeticError(name)
                self.items[t,c]=a
                self.pieces[t][c]=Part(a.ctypes.data,*a.shape)

class Result(ct.Structure):
    _fields_=[('checked',W),('fixed',W),('orbits',W),('represented',W),
              ('count',W*2),('lo',W*2),('hi',W*2),('bad',W)]

def selection(n,r):
    pieces=[]
    for i in range(0,1<<n,1<<20):
        a=np.arange(i,min(i+(1<<20),1<<n),dtype=np.uint32)
        pieces.append(a[np.bitwise_count(a)==r])
    return np.concatenate(pieces).astype(np.uint64)

def join(lib,g,prev,threads):
    k,w=g.k,g.w
    if not (4<=k<=18 and w<=36 and
            65536*2*(w-k+1)*math.factorial(k)**2<2**128):
        raise ValueError('partial-sum bound')
    step=65536
    direct=0
    overall=[0]*8
    with cf.ThreadPoolExecutor(max_workers=threads) as pool:
        for (t,c),v in g.items.items():
            a=selection(c,t)
            left=np.zeros_like(a)
            for i in range(c):
                left=(left<<1)|(a&1)
                a>>=1
            both=int(t==g.T)
            right=selection(w-1-c-both,k-t-1-both)
            right=(right<<(c+both))|(both<<c)|(1<<(w-1))
            if v.shape!=(len(left),len(right)):
                raise ArithmeticError((k,t,c))
            direct+=v.size
            def work(start):
                end=min(start+step,v.size)
                z=Result()
                err=lib.join_orbits(ct.byref(g),ct.byref(prev) if prev else None,
                                    left.ctypes.data,right.ctypes.data,t,c,
                                    start,end,ct.byref(z))
                if err:
                    raise ArithmeticError((k,t,c,err,z.bad))
                return (z.checked,z.fixed,z.orbits,z.represented,*z.count,
                        z.lo[0]+(z.hi[0]<<64),z.lo[1]+(z.hi[1]<<64))
            for fields in pool.map(work,range(0,v.size,step)):
                for j,x in enumerate(fields):overall[j]+=x
    checked,fixed,orbits,represented,even,odd,E,O=overall
    target=math.comb(w-1,k-1)
    # An anchored palindrome of span s has both end bits and (s-1)//2
    # free pairs. An odd number of ones requires an available center.
    pal=sum(math.comb((s-1)//2,(k-2)//2)
            for s in range(k-1,w) if k%2==0 or s%2==0)
    if not (checked==2*direct-target and represented==target and
            fixed==pal and 2*orbits==represented+fixed and
            even==math.comb(2*k,k) and
            odd==(math.comb(2*k-1,k) if prev else 0)):
        raise ArithmeticError((k,overall,pal,direct))
    print(f'k={k} stored={direct} reflected={checked} fixed={fixed} orbits={orbits}'
          f' represented={represented} odd={odd} even={even}',flush=True)
    if prev:print(2*k-1,O,flush=True)
    print(2*k,E,flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--first',type=int,default=4)
    p.add_argument('--last',type=int,default=18)
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--threads',type=int,default=12)
    o=p.parse_args()
    if not 4<=o.first<=o.last<=18:p.error('requires 4 <= first <= last <= 18')
    lib=ct.CDLL(str(o.lib.resolve()))
    lib.prepare_orbits.argtypes=[U]
    lib.join_orbits.argtypes=[ct.POINTER(Board),ct.POINTER(Board),P,P,U,U,W,W,
                              ct.POINTER(Result)]
    if lib.prepare_orbits(min(26,o.last+1+max(2,o.last//2))):
        raise MemoryError('rank precomputation')
    prev=Board(o.first-1,o.out) if o.first>4 else None
    for k in range(o.first,o.last+1):
        g=Board(k,o.out)
        join(lib,g,prev,o.threads)
        prev=g

if __name__=='__main__':main()
