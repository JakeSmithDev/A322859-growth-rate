"""Finite rational tests for the direct Taylor disk of the A322859 rate."""
from fractions import Fraction as F
from math import lcm,comb
from pathlib import Path
import argparse
from certify import require,rev,decimal,product
from range_check import inverse_weights,homogeneous

def powers(p):
    return [F(int(a.numerator),int(a.denominator)) for a in p.coeffs()] or [F(0)]

def norm(p,d):
    num,den=homogeneous(p)
    W,M=inverse_weights(d,len(p)-1)
    return F(max(abs(sum(x*y for x,y in zip(row,num))) for row in M),den*W)

def triangle(a,b,c,j,d):
    # Bound the whole coefficient of order j after summing all triples.
    data=[tuple(homogeneous(p) for p in (a[j-k-l],b[k],c[l]))
          for l in range(j+1) for k in range(j-l+1)]
    den=lcm(*(r*s*t for (_,r),(_,s),(_,t) in data))
    m=2*j
    u=[[0]*(m+1) for _ in range(m+1)]
    for (p,r),(q,s),(v,t) in data:
        w=den//(r*s*t)
        for k,z in enumerate(v):
            for i,y in enumerate(q):
                if not z*y:continue
                coeff=z*y*w
                for h in range(k+1):
                    b1=coeff*(-1)**h*comb(k,h)
                    for l,x in enumerate(p):
                        u[i+k+l][i+h]+=x*b1
    W,M=inverse_weights(d,m)
    max_abs=0
    for row in M:
        y=[sum(t*v for t,v in zip(row,col)) for col in zip(*u)]
        for s in M:
            max_abs=max(max_abs,abs(sum(x*v for x,v in zip(y,s))))
    return F(max_abs,den*W*W)

def direct(m):
    from series import coefficients
    (a,b,h),r=coefficients(2,1,m)
    A,B,L,M=[],[],[],[]
    for x,y,z in zip(a,b,h):
        p,q,e,f=map(powers,[x.at(0),y.at(0),z.at(-1),z.at(0)])
        require(p==rev(p) and q==rev(powers(y.at(1))) and
                e==rev(powers(z.at(1))) and f==rev(f),'reflection')
        A.append(p);B.append(q);L.append(e);M.append(f)
    return (A,B,L,M),[F(int(x.numerator),int(x.denominator)) for x in r]

def constants(m,jmax,stretch,engine):
    if engine in ('jump','both'):tr=direct(m)
    if engine in ('ordinary','both'):
        from rational_series import coefficients
        ordinary=coefficients(m)
        if engine=='both':
            require(ordinary==tr,'jump and unit-panel recursions disagree')
            print('Every factor coefficient and every rate coefficient agrees for both recursions.')
        tr=ordinary
    (A,B,L,M),r=tr
    g=[F(1)]
    print('order  triangle norms rounded up')
    for j in range(1,jmax+1):
        d=stretch*j
        a0=triangle(A,B,list(map(rev,L)),j,d)
        a1=triangle(B,A,M,j,d)
        print(j,decimal(a0,16,True),decimal(a1,16,True))
        g.append(max(a0,a1))
    p=[norm(A[j],stretch*j) for j in range(m)]
    q=[norm(B[j],stretch*j) for j in range(m)]
    t=[max(norm(L[j],stretch*j),norm(M[j],stretch*j)) for j in range(m+1)]
    return g,product(product(p,q),t),t,r

def bound(m,jmax,stretch,engine):
    print('Taylor truncation',m,'bivariate through',jmax,'Bernstein multiplier',stretch)
    g,u,t,r=constants(m,jmax,stretch,engine)
    print('disk radius  low terms  remaining density  total  product defect  section change')
    for rad in ('0.50','0.60','0.70','0.75','0.80'):
        R=F(rad)
        z=sum(x*R**j for j,x in enumerate(g) if j)
        high=sum(u[j]*R**j for j in range(jmax+1,m))
        defect=sum(u[j]*R**j for j in range(m,len(u)))
        delta=sum(t[j]*R**(j-1) for j in range(2,m+1))
        print(rad,*(decimal(x,22,True) for x in (z,high,z+high,defect,delta)),flush=True)
        if R==F(3,4):
            require(z+high<F(69,100),'density exceeds budget')
            require(defect<F(1,10**12),'product defect too large')
            require(delta<F(19,100),'section variation exceeds budget')
    print('All three disk tests at radius 3/4 passed.')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--order',type=int,default=56)
    ap.add_argument('--direct',type=int,default=10)
    ap.add_argument('--stretch',type=int,default=3)
    ap.add_argument('--engine',choices=['ordinary','jump','both'],default='ordinary')
    o=ap.parse_args()
    require(o.stretch>=2 and 0<o.direct<o.order,'degree requirements')
    bound(o.order,o.direct,o.stretch,o.engine)
