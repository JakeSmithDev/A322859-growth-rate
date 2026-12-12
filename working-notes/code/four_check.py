"""Third-order period of A322859. Exact integration, then two finite tests.

Uses standard-library Python. The small density error used below is
proved in Appendix C using the separate rational witness checks.
"""
from pathlib import Path
from math import comb,factorial
from fractions import Fraction as F
from decimal import Decimal, localcontext
import argparse
import json
from certify import cheb,product,integral,decimal,show,require

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data'

def subst(p,c,m):
    return [m**i*sum(a*comb(j,i)*c**(j-i) for j,a in enumerate(p) if j>=i)
            for i in range(len(p))]
def integral_at_edge():
    data=json.loads((DATA/'refined.json').read_text(encoding='ascii'))
    A,B,L,M=(cheb(data[k],data['den']) for k in 'ABLM')
    def value(p,x):return sum(q*x**i for i,q in enumerate(p))
    m=F(1,2)
    scale=value(A,m)**2*value(A,0)*value(A,1)
    def panel(r,kind):
        x=F(r,2)
        if kind=='B':
            return subst(B,x,m) if r<2 else subst(B,2-x,-m)
        if r<0:return subst(L,1+x,m)
        if r<2:return subst(M,x,m)
        return subst(L,2-x,-m)
    s=0
    for r in range(3):
        p=product(product(panel(r,'B'),panel(r+1,'B')),
                  product(panel(r,'H'),panel(r-1,'H')))
        v=scale*integral(product(p,p))/4
        s+=v
        print('interval',r,'trial integral',decimal(v,24))
    v=s/2
    err=F(3,8)*4*F(13,10)**3*F(2,10**21)
    require(err<F(7,10**21),'error allowance')
    print('trial integral / 2 =',decimal(v,26))
    show('Delta_4',(v-err,v+err),22)
    return v

def grid():
    vals={}
    for row in (DATA/'correction-four.txt').read_text(encoding='ascii').splitlines():
        p=row.split()
        if p[0].isdigit():vals[int(p[0])]=Decimal(p[-3])
    print('n  n^2(gamma_n-gamma), next three, gap 0-2, gap 1-3')
    g=Decimal('.04276519952432274')
    for n in sorted(vals):
        if n%4:continue
        y=[(n+j)**2*(vals[n+j]-g) for j in range(4)]
        print(n,*[format(x,'.9f') for x in (*y,y[0]-y[2],y[1]-y[3])])

def differences(path):
    # The third step-two difference kills any quadratic in n.
    with localcontext() as ctx:
        ctx.prec=55
        D=Decimal
        V=D('-0.2424664741216269144409429092432040892520708016916')
        C=D('1.58227309531885453656')
        tab=dict(tuple(map(int,l.split())) for l in path.read_text(encoding='ascii').splitlines() if l.strip())
        def y(n):return n**3*((D(tab[n])/factorial(n)/C).ln()-n*V)
        def filt(n,k):
            v=sum((-1)**i*comb(k,i)*y(n-2*i) for i in range(k+1))
            return v*(-1)**(n//2)/2**(k-1)
        print('n  alternating difference order 3, 4, 5, 6')
        for n in range(14,max(tab)+1):
            print(n,*[format(filt(n,k),'.9f') for k in range(3,7)])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--counts',type=Path)
    a=p.parse_args()
    integral_at_edge()
    grid()
    if a.counts:differences(a.counts)
