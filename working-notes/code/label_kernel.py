"""Individual score interactions from the stored integral inverse trials.

Uses standard-library rationals. The error budgets attached to these inputs
are checked separately by green_check.py and edge.py. See Appendix B.12.
"""
from fractions import Fraction as F
from pathlib import Path
from math import factorial
import json
from certify import show,require

ROOT=Path(__file__).resolve().parents[1]
JG=F(7,10**18)
ECOV=F(8,10**18)

def load(name):
    return json.loads((ROOT/'data'/name).read_text(encoding='ascii'))

def fold(s):
    i=s//1
    x=2*(s-i)
    if x>1:return 2-x,-i,-1
    return x,i,1

def kernel(G,s,t,par):
    (x,i,a),(y,j,b)=sorted([fold(s),fold(t)])
    assert 0<=x<=y<=1 and -1<=i<=1 and -1<=j<=1 and par in (-1,1)
    z=F(0)
    basis=[x**l*y**(k-l) for k in range(G['degree']+1) for l in range(k+1)]
    for tag,d,mult in [('full',6,1),('diff',4,par)]:
        q=(d-2+i)*d+d-2+j
        u,v=G[tag+'1'],G[tag+'-1']
        assert len(u)==len(v)==len(basis)
        z+=sum(mult*w*(r[q]+a*b*h[q]) for w,r,h in zip(basis,u,v))
    return z/G['scale']

def vacancy(T,s):
    if s>1:s=1-s
    key,x=('L',s+1) if s<0 else ('M',s)
    assert 0<=x<=1
    a=F(1)
    b=2*x-1
    y=F(0)
    for c in T[key]:
        y+=a*c
        a,b=b,2*(2*x-1)*b-a
    return y/T['den']

def exp_bounds(x):
    assert F(-1)<=x<=0
    low=sum(x**k/factorial(k) for k in range(28))
    return low,low+x**28/factorial(28)

def main():
    G,T=load('green.json'),load('edge.json')
    a=F(1,2)
    for s,t in [(a,a),(F(0),F(1)),(-a,1+a),(F(0),F(0)),(F(0),a)]:
        h,g=vacancy(T,s),vacancy(T,t)
        require(0<h<=1 and 0<g<=1,'vacancy range')
        for bit in (1,-1):
            j=kernel(G,s,t,bit)
            c=-h*g*j
            print('points',s,t,'parity product',bit)
            require(abs(j)<F(17,10),'kernel range')
            show('J',(j-JG,j+JG),18)
            show('limiting n times covariance',(c-ECOV,c+ECOV),18)
    equal=kernel(G,a,a,1)
    opposite=kernel(G,a,a,-1)
    for name,x in [('one parity',equal),('balanced parity',(equal+opposite)/2)]:
        lo=exp_bounds(-(x+JG)/2)[0]
        hi=exp_bounds(-(x-JG)/2)[1]
        show('central square-root vacancy ratio '+name,(lo,hi),18)
    require(0<opposite<equal,'center ordering')
    require(kernel(G,F(0),F(1),-1)<-F(1,4),'sign change')
    require(kernel(G,-a,1+a,1)<-F(1,30),'same-parity sign change')

if __name__=='__main__':main()
