"""Rigorous coefficient arithmetic for the variance in (273), Python stdlib."""
from fractions import Fraction as F
from pathlib import Path
import json
from certify import decimal

def cmul(a,b):
    # Twice the Chebyshev product. The larger subscript is at most 2d.
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if not x:continue
        for j,y in enumerate(b):
            v=x*y
            c[i+j]+=v
            c[abs(i-j)]+=v
    return c

def mean(a):
    return sum(F(a[i],1-i*i) for i in range(0,len(a),2))

def log_trial():
    source=json.loads((Path(__file__).resolve().parents[1]/'data/edge.json').read_text(encoding='ascii'))
    b=source['B']
    assert len(b)==161 and b[0]>0 and all(type(x) is int for x in b)
    x=[0]+b[1:]
    radius=F(21,100)
    assert F(sum(map(abs,x)),b[0])<radius
    N=112
    D=10**85
    p=[D]+[0]*160
    s=[0]*161
    ep=F(0)
    err=F(0)
    for j in range(1,N+1):
        q=cmul(p,x)
        p=[v//(2*b[0]) for v in q[:161]]
        ep=radius*ep+F(161,D)+F(sum(map(abs,q[161:])),2*D*b[0])
        sign=(-1)**(j+1)
        s=[u+(sign*v)//j for u,v in zip(s,p)]
        err+=ep/j+F(161,D)
    err+=radius**(N+1)/((N+1)*(1-radius))
    assert sum(map(abs,s))<D//2 and err<F(1,10**70)
    # Section 21.1 applied to the edge residual <=2e-134.
    err+=2*208036*F(2,10**134)
    return s,D,err,N

def main():
    s,D,err,N=log_trial()
    mu=mean(s)/D
    m2=mean(cmul(s,s))/(2*D*D)
    center=(m2-mu**2)/2
    rad=2*err
    print('Chebyshev degree',len(s)-1,'log powers',N,'integer scale',D)
    print('log error after removing a constant <=',decimal(err,82,True))
    print('variance in (273) [',decimal(center-rad,70),',',decimal(center+rad,70,True),']')
    assert F(29,10000)<center-rad<center+rad<F(2,100)

if __name__=='__main__':main()
