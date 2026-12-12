"""Finite rank entropy estimates in Section 36. Standard library only.
The admissible errors for the true optimizer are justified in Sections 21
and 36. The small-n estimates do not use the permutation counts.
"""
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
from math import factorial
import argparse
import json
from certify import (cheb, decimal, integral, product, rev, scale, add,
                     average_with_reverse, require)

ROOT=Path(__file__).resolve().parents[1]
m=10**25

def floor25(x):
    return (x.numerator*m//x.denominator)

@lru_cache(None)
def elementary_log(x):
    require(1<=x<=2,'unit log argument')
    t=(x-1)/(x+1)
    y=sum(2*t**j/j for j in range(1,64,2))
    r=2*t**65/(65*(1-t))
    return F(floor25(y),m),F(floor25(y+r)+1,m)

@lru_cache(None)
def logs(x):
    x=F(x)
    require(x>=1,'log argument')
    e=0
    while x>2:
        x/=2
        e+=1
    a,b=elementary_log(x)
    c,d=elementary_log(F(2))
    return a+e*c,b+e*d

def profile():
    data=json.loads((ROOT/'data/refined.json').read_bytes())
    A,B=[cheb(data[key],data['den']) for key in ('A','B')]
    a,b=map(integral,(A,B))
    va=integral(product(A,A))-a*a
    vb=integral(product(B,B))-b*b
    central=sum(x*(1-F(1,2**(j+1)))/(j+1) for j,x in enumerate(B))
    # Using [p,q] from 6.6 and the factorial method of 6.6
    def correl(p,q):
        rq=rev(q);w=[F(0)]*(len(p)+len(q))
        for i,x in enumerate(p):
            for j,y in enumerate(rq):
                w[i+j+1]+=x*y*F(factorial(i)*factorial(j),factorial(i+j+1))
        return rev(w)
    outer=scale(rev(correl(B,A)),F(1,2))
    center=average_with_reverse(correl(A,B))
    g2=2*integral(product(outer,outer))+integral(product(center,center))
    require(2*integral(outer)+integral(center)==a*b,'section integral')
    for name,x in [('mean A times mean B',a*b),('central half of B',central),
                   ('variance A',va),('variance B',vb),('integral of c^2',g2)]:
        print(name,'[',decimal(x,17),decimal(x,17,True),']')
    eps=F(1,10**12)
    require(F('1.7049')+eps<a*b<F('1.705')-eps,'mean product')
    require(central+eps<F('.91'),'central integral')
    require((va+eps)*(vb+eps)<F('.005')**2,'covariance')
    require(g2+eps<F('1.262'),'section square')
    # Endpoint estimates, harmonic sum and elementary scalar bounds.
    l,h=logs(2)
    require(F('.6931')<l<h<F('.6932'),'log 2')
    require(logs(F('1.695'))[1]<F('.53'),'rank zero')
    require(logs(F('2.01'))[1]<F('.70'),'rank loss')
    W=sum(F(36-k-1,(36-1)*(k+1)) for k in range(36))
    print('W(36) [',decimal(W,15),decimal(W,15,True),']')
    require(F('3.26')<W<F('3.27') and W<logs(36)[0]-F('.31') and logs(36)[1]<F('3.60'),'harmonic estimate')
    require(logs(50)[1]<4 and logs(2500)[1]<8,'large n')
    require(sum(F('3.81')**k/factorial(k) for k in range(13))>45,'exponential bound')
    require(F('.30')*F('.98')*F('.06')*F('1.15')**2>F('.023'),'variance')
    require(F('.699')*h<2*F('.24246'),'power comparison')
    print('All scalar tests passed.')

def small(n):
    # k=0 has zero entropy. Freeze the other weights at a constant
    # coordinate product and take the worst n eligible linear terms.
    c=F(17,10)
    counts=[0]*(3*n)
    for i in range(n):
        for j in range(n):
            counts[2*j-i+n]+=1
    v=-(n-1)*(1+logs(c)[0])
    scores=[]
    for num in sorted(set(counts)-{0}):
        K=num*c/n
        g=F(0)
        for k in range(1,n):
            u=F(k,n-1)
            b=u*F(k-1,n-2)
            s=1+u*K
            v+=counts.count(num)*u*K/((k+1)*s)
            g+=logs(s)[1]+((b-u)*n*K+(1-b)*c)/((k+1)*s)
        scores.extend([g]*counts.count(num))
    v+=sum(sorted(scores)[-n:])/n
    goal=F('.699')*logs(n)[0]-n*F('.24247')
    require(v<goal,('upper bound',n))
    print(n,decimal(v,13,True),decimal(goal,13),decimal(goal-v,13))

def numerical(path):
    print('n log(P_n/rho^n)/log(n) interval')
    for line in path.read_text(encoding='ascii').splitlines():
        n,x=map(int,line.split())
        if n<2:continue
        # -log rho is bounded separately by the proof in Section 6.
        a,b=logs(F(factorial(n),x))
        c,d=logs(n)
        lo=(F('.242466474121626914440942909243204089252070')*n-b)/d
        hi=(F('.242466474121626914440942909243204089252078')*n-a)/c
        require(0<lo<=hi and (n==2 or hi<F('.699')),'comparison')
        print(n,decimal(lo,15),decimal(hi,15,True))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--counts',type=Path)
    args=ap.parse_args()
    profile()
    print('n upper log P lower comparison certified gap')
    for n in range(3,36):
        small(n)
    if args.counts:numerical(args.counts)
