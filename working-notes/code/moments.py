"""Exact local marks and moments through n=22. Independent of the GPU tables.
Build moments.c as a C11 shared library. Run from the project root.
"""
import argparse
import ctypes as ct
import concurrent.futures as cf
import itertools
import math
from pathlib import Path
import numpy as np

def masks(n,k):
    a=np.arange(1<<n,dtype=np.uint32)
    return a[np.bitwise_count(a)==k]

def all_records(lib,sets,n,k,threads):
    splits=masks(k,k//2)
    q=((n-1)//2+1)//2
    bound=k*k//4*(n-1)
    if not (4<=n<=22 and 2<=k<=11 and
            math.factorial(k)*bound**4<2**63 and
            math.factorial(k//2)*(2*bound)**4<2**63):
        raise ArithmeticError('signed 64-bit bound')
    if not sets.flags.c_contiguous:raise ValueError('noncontiguous sets')
    out=np.empty((len(sets),10),dtype=np.int64)
    step=max(1,len(sets)//(threads*30))
    def job(i):
        count=min(step,len(sets)-i)
        result=lib.moments(n,k,q,sets[i:].ctypes.data,count,
                           splits.ctypes.data,len(splits),out[i:].ctypes.data)
        if result:raise ArithmeticError(('C stage',result))
    with cf.ThreadPoolExecutor(max_workers=threads) as pool:
        list(pool.map(job,range(0,len(sets),step)))
    if out[:,0].min()<1 or out[:,0].max()>math.factorial(k):
        raise ArithmeticError('ordering count bounds')
    return out

def exact(lib,n,threads):
    k=(n+1)//2
    ss=masks(n,k)
    a=all_records(lib,ss,n,k,threads)
    if n%2==0:
        b=a[::-1]
    else:
        b=all_records(lib,((1<<n)-1)^ss,n,n-k,threads)
    nsum=n*(n-1)//2
    if not np.all(a[:,-1]+b[:,-1]==nsum):raise ArithmeticError('complements')
    total=first=second=both=occupied=0
    x1=x2=x3=x4=0
    odd=n%2
    line_odd=((n-1)//2)%2
    for L,R in zip(a.tolist(),b.tolist()):
        l,fl,el,bl,ol,la,lb,lc,ld,sx=L
        r,fr,er,br,orr,ra,rb,rc,rd,sy=R
        shift=(k-1)*sx+(n-k)*sy
        t0=l*r
        t1=l*ra+la*r
        t2=l*rb+2*la*ra+lb*r
        t3=l*rc+3*la*rb+3*lb*ra+lc*r
        t4=l*rd+4*la*rc+6*lb*rb+4*lc*ra+ld*r
        total+=t0
        first+=fl*r
        second+=el*r if odd else l*er
        both+=bl*r if odd else fl*er
        occupied+=l*orr if line_odd else ol*r
        x1+=t1+shift*t0
        x2+=t2+2*shift*t1+shift**2*t0
        x3+=t3+3*shift*t2+3*shift**2*t1+shift**3*t0
        x4+=t4+4*shift*t3+6*shift**2*t2+4*shift**3*t1+shift**4*t0
    if first!=second:raise ArithmeticError('reversal symmetry')
    return [total,first,both,occupied,x1,x2,x3,x4]

def brute(n):
    out=[0]*8
    for p in itertools.permutations(range(n)):
        scores={2*x-i for i,x in enumerate(p)}
        if len(scores)!=n:continue
        z=sum(i*x for i,x in enumerate(p))
        terms=[1,p[0]==0,p[0]==0 and p[-1]==n-1,(n-1)//2 in scores,z,z*z,z**3,z**4]
        out=[x+y for x,y in zip(out,terms)]
    return out

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--lib',type=Path,required=True)
    parser.add_argument('--threads',type=int,default=12)
    parser.add_argument('--first',type=int,default=4)
    parser.add_argument('--last',type=int,default=22)
    parser.add_argument('--counts',type=Path,default=Path('data/direct24.txt'))
    o=parser.parse_args()
    if not 4<=o.first<=o.last<=22:parser.error('4 <= first <= last <= 22')
    lib=ct.CDLL(str(o.lib.resolve()))
    I,P=ct.c_int,ct.c_void_p
    lib.moments.argtypes=[I,I,I,P,I,P,I,P]
    tab=dict(tuple(map(int,s.split())) for s in o.counts.read_text().splitlines() if s.strip())
    print('n total firstCorner bothCorners centralScoreOccupied sumZ sumZ2 sumZ3 sumZ4')
    for n in range(o.first,o.last+1):
        v=exact(lib,n,o.threads)
        if v[0]!=tab[n] or (n<=9 and v!=brute(n)):
            raise ArithmeticError((n,v))
        print(n,*v,flush=True)
if __name__=='__main__':main()
