"""Low/high score separation with seven recursive products. Standard library.

Demonstrates the time and space bounds in Section 12.10. For clarity the
ring of truncated polynomials is represented by the integers modulo 2^B
with Kronecker substitution instead. B is large enough to prevent carries
between degrees in every *ordinary, unsigned* polynomial product at the
output of a complete matrix multiplication. The signs over slots are
handled by a separate subtraction of two such products.
"""
from collections import Counter
from math import factorial,gcd
import argparse

def seven(a,b,mod,leaf):
    """Flat row-major matrices, with four contiguous recursive quadrants
    after the split. The arithmetic is in Z/mod.
    """
    if len(a)==1:return [a[0]*b[0]%mod]
    n=(len(a).bit_length()-1)//2
    d=1<<n
    h=d//2
    if d<=leaf:
        return [sum(a[i*d+j]*b[j*d+k] for j in range(d))%mod
                for i in range(d) for k in range(d)]
    def split(x):
        return [[x[(i+u)*d+(j+v)] for i in range(h) for j in range(h)]
                for u in (0,h) for v in (0,h)]
    def add(x,y):
        return [(i+j)%mod for i,j in zip(x,y)]
    def sub(x,y):
        return [(i-j)%mod for i,j in zip(x,y)]
    def f(x,y):return seven(x,y,mod,leaf)
    A,B,C,D=split(a)
    E,F,G,H=split(b)
    s=f(add(A,D),add(E,H))
    t=f(add(C,D),E)
    w=f(A,sub(F,H))
    x=f(D,sub(G,E))
    y=f(add(A,B),H)
    z=f(sub(C,A),add(E,F))
    q=f(sub(B,D),add(G,H))
    tl=add(sub(add(s,x),y),q)
    tr=add(w,y)
    bl=add(t,x)
    br=add(add(sub(s,t),w),z)
    return [v for left,right in ((tl,tr),(bl,br)) for i in range(h)
            for v in left[i*h:(i+1)*h]+right[i*h:(i+1)*h]]

def subsets(values):
    s=[()]
    for x in values:s+=[t+(x,) for t in s]
    return s

def count(n,u=2,v=1,leaf=1):
    u,v=sorted((abs(u),abs(v)),reverse=True)
    if not u:return int(n<=1)
    if not v:return factorial(n)
    g=gcd(u,v)
    u,v=u//g,v//g
    if u>=n:return factorial(n)
    q,r=divmod(n,u)
    k=q+int(bool(r))
    if v==1:
        d=min(q,(n-k+1)//2)
        low=list(range(d))
        high=list(range(n-d,n))
        def first(s):return s<d
    else:
        d=q
        low=list(range(0,n,v))[:d]
        high=list(range(1,n,v))[:d]
        def first(s):return s%v==0
    mid=[x for x in range(n) if x not in low+high]
    h=1<<d
    a,b=subsets(low),subsets(high)
    assert len(a)==len(b)==h
    # Absolute coefficients before slot signs are bounded by
    # 2^d (1+n^2)^k for each entry, even before taking a residue.
    bits=d+k*(1+n*n).bit_length()+1
    base=1<<bits
    def evaluate(size,center):
        mod=base**(size+1)
        out=[0]*(h*h)
        for u0 in range(1<<(size-d)):
            fixed=tuple(j for j in range(d,size) if (u0>>(j-d))&1)
            U=[s+fixed for s in subsets(range(d))]
            def entry(T,I,L):
                c=Counter(x-v*i for x in T+center for i in I if first(x-v*i)==L)
                y=1
                for val in c.values():y=y*(1+val*base)%mod
                return y
            left=[entry(A,I,True) for A in a for I in U]
            right=[entry(B,I,False) for I in U for B in b]
            for neg in range(2):
                x=[value if (size-len(U[j%h]))%2==neg else 0
                   for j,value in enumerate(left)]
                z=seven(x,right,mod,leaf)
                for j,w in enumerate(z):
                    out[j]+=(-1)**neg*(w>>(size*bits))
        if min(out)<0 or max(out)>n**size:raise ArithmeticError('bad coefficient')
        return out
    total=0
    # Enumerate center sets by one integer to keep the working space small.
    for i in range(1<<len(mid)):
        center=tuple(x for j,x in enumerate(mid) if (i>>j)&1)
        small=evaluate(q,center)
        large=evaluate(k,center) if r else None
        for j,x in enumerate(small):
            t=len(a[j//h])+len(b[j%h])+len(center)
            total+=(-1)**(n-t)*x**(u-r)*(large[j]**r if r else 1)
    return total

def run(last,leaf):
    from subset_sums import count as direct
    for u,v in [(2,1),(3,1),(3,2),(4,3),(1,1)]:
        end=min(last,9) if u==1 else last
        print('pair',u,v,'leaf',leaf)
        for n in range(end+1):
            x=count(n,u,v,leaf)
            if x!=direct(n,u,v):raise ArithmeticError((n,u,v,x))
            print(n,x,flush=True)
    print('All comparisons passed.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--last',type=int,default=11)
    p.add_argument('--leaf',type=int,default=1)
    a=p.parse_args()
    run(a.last,a.leaf)
