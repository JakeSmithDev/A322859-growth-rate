"""Second rational check, entirely in the Bernstein basis. Standard library."""
from fractions import Fraction as F
from math import comb as C
from pathlib import Path

def require(x):
    if not x: raise ArithmeticError('witness failed')

def mul(p,q):
    r,s=len(p)-1,len(q)-1
    a=[F(0)]*(r+s+1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            a[i+j]+=x*y*F(C(r,i)*C(s,j),C(r+s,i+j))
    return a

def integrate(p,q):
    # Coefficients of int_0^(1-t) p(x)q(t+x) dx.
    d=len(p)-1
    require(len(q)==d+1)
    a=[F(0)]*(2*d+2)
    for r in range(d+1):
        for s in range(d+1):
            m=r+s
            z=sum(p[i]*q[d-s+j]*F(C(r,i)*C(s,j),(m+1)*C(m,i+j))
                  for i in range(r+1) for j in range(s+1))
            a[2*d-m]+=z*F(C(d,r)*C(d,s),C(2*d+1,m+1))
    return a

def plus(p,q):
    require(len(p)==len(q))
    return [x+y for x,y in zip(p,q)]

def sym(p):
    return [(x+y)/2 for x,y in zip(p,p[::-1])]

def excess(p):
    m=max(abs(x-1) for x in p)
    return -((-m.numerator*10**12)//m.denominator)

def check(path):
    rows=[list(map(int,x.split())) for x in path.read_text().splitlines()]
    require(len(rows)==13 and all(len(r)==4 for r in rows))
    A,B,L,M=[[F(x,10**10) for x in col] for col in zip(*rows)]
    require(A==A[::-1] and M==M[::-1])
    for name,p in [('A',A),('B',B),('L',L),('M',M)]:
        print(name,"min and max coefficients x 10^10:",min(p)*10**10,max(p)*10**10)
    require(F(938,1000)<min(A)<=max(A)<F(1043,1000))
    require(F(1357,1000)<min(B)<=max(B)<F(1901,1000))
    require(min(L+M)>F(517,1000) and max(L+M)<=1)
    row=mul(A,sym(plus(integrate(B,L)[::-1],integrate(M,B))))
    col=mul(B,plus(integrate(A,M[::-1])[::-1],integrate(L[::-1],A)))
    left=mul(L,[1+x/2 for x in integrate(B,A)[::-1]])
    mid=mul(M,[1+x for x in sym(integrate(A,B))])
    require(all(len(p)==38 for p in (row,col,left,mid)))
    errs=[excess(p) for p in (row,col,left,mid)]
    print("outward ceilings of maxima x 10^12 (row, column, left, middle):",*errs)
    require(max(errs)<=1000)
    require(sum(row)==sum(col))
    require(sum(left)*2+sum(mid)-sum(row)==F(38,13)*sum(plus(plus(L,L),M)))
    print("All rational tests passed.")

if __name__=='__main__':
    check(Path(__file__).resolve().parents[1]/'data'/'bernstein.txt')
