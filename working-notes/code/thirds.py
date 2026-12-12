"""Exact polynomial integrals for the order-five oscillations.

Only standard-library Python. The uniform error for the trial density
comes from the comparison in Appendix C.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb,lcm
from pathlib import Path
import json
from certify import cheb,product,show,require,decimal
DATA=Path(__file__).resolve().parents[1]/'data'

def compute():
    trial=json.loads((DATA/'refined.json').read_text(encoding='ascii'))
    Q=trial['den']
    polys={k:[int(c) for c in cheb(trial[k],1)] for k in 'ABLM'}
    d=max(len(p)-1 for p in polys.values())
    D=Q*6**d
    @lru_cache(None)
    def subst(k,a,b):
        # D times the trial polynomial at (a+bt)/6.
        require(0<=a<=6 and 0<=a+b<=6,'bad unit argument')
        p=polys[k]
        return [b**j*sum(c*comb(i,j)*a**(i-j)*6**(d-i) for i,c in enumerate(p) if i>=j)
                for j in range(d+1 if b else 1)]
    @lru_cache(None)
    def density(transpose,i,j):
        # G(i/3,(j+t)/6), multiplied by D^3, on 0<t<1.
        x,u,y,v=(j,1,2*i,0) if transpose else (2*i,0,j,1)
        z,w=2*y,2*v
        s,r=z-x,w-u
        a=subst('A',x,u)
        b=subst('B',z,w) if 2*z+w<12 else subst('B',12-z,-w)
        h=(subst('L',s+6,r) if 2*s+r<0 else
           subst('M',s,r) if 2*s+r<12 else subst('L',12-s,-r))
        return product(product(a,b),h)
    def evaluate(transpose,kind):
        t=4 if transpose else 1       # six times A/(3B)
        count=6-(1 if kind=='V' else 2)*t
        total=F(0)
        for j in range(count):
            a=[1]
            for i in range(3):
                cols=(j,j+t) if kind=='V' else (j+i*t,j+i*t)
                rows=(1,3*int(i==2)) if kind=='U' else (i,i+1)
                for row,col in zip(rows,cols):
                    a=product(a,density(transpose,row,col))
            K=lcm(*range(1,len(a)+1))
            total+=F(sum(c*(K//(k+1)) for k,c in enumerate(a)),6*K*D**18)
        err=6*F(13,10)**5*F(2,10**21)*max(count,0)/6
        label=('columns ' if transpose else 'rows ')+kind
        print(label,'pieces',max(0,count),'trial',decimal(total,24))
        show(label,(total-err,total+err),21)
        return total,err
    def enclose(label,v):
        a,b=v
        require(a>b,'positive amplitude')
        show(label,(a-b,a+b),21)
    mul=lambda t,p:tuple(t*x for x in p)
    add=lambda *ps:tuple(map(sum,zip(*ps)))
    print('degree',d,'trial denominator',Q)
    row,col=([evaluate(i,k) for k in 'UVW'] for i in [False,True])
    c=mul(F(8,9),add(*row))
    s=mul(F(8,9),row[0])
    cc=mul(F(8,9),add(*col))
    enclose('cos(pi n/3)',mul(F(3,2),c))
    enclose('sin(pi n/3)/sqrt(3)',mul(F(3,2),s))
    enclose('cos(2pi n/3)',add(mul(F(1,2),c),cc))
    enclose('minus sin(2pi n/3)/sqrt(3)',mul(F(1,2),s))
    print('All integral checks passed.')

if __name__=='__main__':
    compute()
