"""Count zero choices at the next slot, for one parity and for the full board."""
import argparse,ctypes as ct,sys,time
from concurrent.futures import ThreadPoolExecutor
from math import prod,factorial
from pathlib import Path
from combine_fast import Side,Lookup,library,verify,P,U,Q

def tasks(k,levels):
    n=2*k
    def place(x,d,free,targets):
        if d==k-levels:
            if tuple(x)<tuple(n-x[j]-1-(k-j) for j in range(len(x))):
                yield (d,free,targets)
            return
        opts=free&(free>>d)
        while opts:
            v=opts&-opts
            yield from place(x+[v.bit_length()-1],d-1,free^v^(v<<d),targets|(v<<d))
            opts^=v
    yield from place([],k,(1<<n)-1,0)

def count(o,lib,pool,k):
    levels=3 if k>=12 else 2
    job=list(tasks(k,levels))
    assert prod(range(1,2*k,2))<1<<64 and prod(range(1,2*k,2))*factorial(k)<1<<128
    if o.out:
        tab=Side(Lookup(o.out,k,2*k+1))
        verify(lib,tab)
        ptr=ct.byref(tab)
    else:ptr=None
    def worker(x):
        r=(Q*3)()
        if lib.obstruct(ptr,k,*x,o.mode,r):raise ArithmeticError('table error')
        return r[0],r[1]+(r[2]<<64)
    if o.sample:
        from random import Random
        job=Random(322859).sample(job,min(o.sample,len(job)))
    h=w=0
    for i,(x,y) in enumerate(pool.map(worker,job),1):
        h+=x
        w+=y
        if k>=16 and i%200==0:print(k,i,'of',len(job),'prefixes',h,w,file=sys.stderr,flush=True)
    return len(job),h,w

def signed(lib,pool,k):
    assert prod(range(max(k,2*k-12),2*k))<1<<63
    n=1<<(2*k-1)
    step=1<<21
    assert prod(range(k,2*k))*step<1<<127
    def worker(i):
        r=(Q*2)()
        if lib.signsum(k,i,min(i+step,n),r):raise ArithmeticError('sign error')
        v=r[0]+(r[1]<<64)
        return v-(1<<128) if v>>127 else v
    t=0
    block=step*512
    for i in range(0,n,block):
        t+=sum(pool.map(worker,range(i,min(i+block,n),step)))
        if k>=20 and i%(block*128)==0:print('sign',k,i,n,file=sys.stderr,flush=True)
    assert t>=0 and t%n==0
    return t//n

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--out',type=Path)
    p.add_argument('--first',type=int,default=4)
    p.add_argument('--last',type=int,default=13)
    p.add_argument('--mode',type=int,default=1,choices=(0,1,2))
    p.add_argument('--threads',type=int,default=8)
    p.add_argument('--sample',type=int,default=0)
    p.add_argument('--sign',action='store_true')
    o=p.parse_args()
    assert 1<=o.first<=o.last<=(21 if o.sign else 17)
    lib=library(o.lib)
    lib.obstruct.argtypes=[P,U,U,Q,Q,U,P]
    lib.signsum.argtypes=[ct.c_int,Q,Q,P]
    print('k sign_sum_count' if o.sign else 'k prefixes pairings weighted')
    with ThreadPoolExecutor(max_workers=o.threads) as pool:
        for k in range(o.first,o.last+1):
            start=time.perf_counter()
            if o.sign:
                print(k,signed(lib,pool,k),flush=True)
            else:
                if k<4 or k%4 in (2,3):continue
                print(k,*count(o,lib,pool,k),flush=True)
            print('k',k,'seconds',round(time.perf_counter()-start,4),file=sys.stderr,flush=True)
if __name__=='__main__':main()
