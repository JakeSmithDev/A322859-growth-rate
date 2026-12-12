"""Weighted integral comparison for the outer score intervals, stdlib only.

All polynomial enclosures use local Bernstein coefficients. Subsequent
enclosures are integer multiples of 10^(-12), rounded out at each operation.
"""
from pathlib import Path
import json
from math import comb,factorial
from fractions import Fraction as F
from edge import powers
from certify import decimal

S=10**12

def deriv(p):
    return [i*u for i,u in enumerate(p) if i]

def pieces(p,den,N,err=1):
    d=len(p)-1
    D=factorial(d)*den*N**d
    pp=[u*N**(d-i) for i,u in enumerate(p)]
    M=[[comb(i,h) for i in range(h,d+1)] for h in range(d+1)]
    R=[[comb(l,h)*(factorial(d)//comb(d,h)) for h in range(l+1)]
       for l in range(d+1)]
    out=[]
    for j in range(N):
        x=[j**i for i in range(d+1)]
        v=[sum(pp[h+i]*x[i]*m for i,m in enumerate(row))
           for h,row in enumerate(M)]
        b=[sum(v[h]*m for h,m in enumerate(row)) for row in R]
        out.append((min(b)*S//D-err,-(-max(b)*S//D)+err))
    return out

def plus(x,y):
    return (x[0]+y[0],x[1]+y[1])
def times(x,y):
    a,b=x;c,d=y
    m=(a*c,a*d,b*c,b*d)
    return (min(m)//S,-(-max(m)//S))
def bound(x):
    return max(-x[0],x[1])
def union(x,y):
    return (min(x[0],y[0]),max(x[1],y[1]))
def up(x,y):
    assert x>=0 and y>=0
    return -(-(x*y)//S)

def check(N):
    raw=json.loads(Path('data/refined.json').read_text(encoding='ascii'))
    den=raw['den']
    aa,bb,ll=[powers(raw[n]) for n in 'ABL']
    a=pieces(aa,den,N)
    da=pieces(deriv(aa),den,N)
    b=pieces(bb,den,N)
    db=pieces(deriv(bb),den,N)
    # Keep beta'' unperturbed. The bound for the true log second
    # derivative is applied to the complete quotient below.
    ddb=pieces(deriv(deriv(bb)),den,N,err=0)
    l=pieces(ll,den,N)
    a1=(sum(aa)*S//den-1,-(-sum(aa)*S//den)+1)
    assert min(t[0] for t in a+b+l+[a1])>0
    g=[times(times(a1,x),y) for x,y in zip(b,l)]
    w=[S-(-4*S*i**6//N**6) for i in range(N+1)]
    lo=[S+4*S*i**6//N**6 for i in range(N)]
    curvature=[]
    for x,y,z in zip(b,db,ddb):
        # Upper bound on 4 | (beta beta''-(beta')^2) / beta^2 |.
        p=times(x,z)
        q=times(y,y)
        m=bound((p[0]-q[1],p[1]-q[0]))
        curvature.append(-(-4*m*S*S//(x[0]*x[0]))+10**4)
    row=[0]*N
    col=[0]*N
    for i in range(N):
        for j in range(i+1):
            h=N+j-i
            x=union(a[h-1],a[min(h,N-1)])
            y=union(da[h-1],da[min(h,N-1)])
            ker=2*bound(times(l[i],plus(times(y,b[j]),times(x,db[j]))))
            v=up(g[i][1],ker)
            row[i]+=up(v,w[j+1])
            col[j]+=up(v,w[i+1])
    margin=[]
    for i in range(N):
        # Each box has length 1/(2N), and the bound uses 2 times the integrals.
        m=2*F(g[i][0],S)**2-F(curvature[i],2*S)-F(row[i]+col[i],N*lo[i])
        margin.append(m)
    print('N',N,'max abs b_second <=',decimal(F(max(curvature),S),10,True),
          'min weighted margin >=',decimal(min(margin),10),'index',margin.index(min(margin)))
    if N>=256:
        assert min(margin)>F(1,5)

if __name__=='__main__':
    for size in (64,128,256):check(size)
