"""Direct quadrature comparison for the rectangle and a sorting test."""
from pathlib import Path
import json
from itertools import permutations
from mpmath import mp

def sorting():
    def fill(a):
        return sum(len(set(x-i for i,x in enumerate(p)))==len(a) for p in permutations(a))
    a,b=(0,2,4,8),(1,3,5,7)
    u=sorted(a+b)
    ans=[]
    for x,y in [(a,b),(tuple(u[::2]),tuple(u[1::2]))]:
        l,h=fill(x),fill(y)
        print('lists',x,y,'counts',l,h,'product',l*h)
        ans.append(l*h)
    assert ans==[224,196]

def polynomial(c,S):
    # Recursively evaluate the cosine polynomial as an ordinary
    # polynomial by backward Clenshaw with integer coefficients.
    a=[0]*(len(c)+1)
    b=a.copy()
    for z in reversed(c[1:]):
        lhs=[-2*v-w for v,w in zip(a,b)]
        for j in range(1,len(a)):lhs[j]+=4*a[j-1]
        lhs[0]+=z
        b,a=a,lhs
    u=[-v-w for v,w in zip(a,b)]
    for j in range(1,len(a)):u[j]+=2*a[j-1]
    u[0]+=c[0]
    assert u[-1]==0
    p=[mp.mpf(z)/S for z in reversed(u[:-1])]
    return lambda x:mp.polyval(p,x)

def gauss(n):
    X,W=mp.gauss_quadrature(n,'legendre')
    return [((x+1)/2,w/2) for x,w in zip(X,W)]

def check(t,inner,outer):
    data=Path('data')
    d=json.loads((data/f'group{t}.json').read_text(encoding='ascii'))
    A,L,M=[polynomial(d[v],d['den']) for v in 'ALM']
    def C(y):
        low=mp.fsum(w*A(y*x)*M(y*(1-x)) for x,w in inner)
        high=mp.fsum(w*A(y+(1-y)*x)*L(1-(1-y)*x) for x,w in inner)
        return y*low+(1-y)*high
    # Direct formula (274k). No derivative ratios or corner evaluation.
    z=mp.fsum(w*(2*mp.log(1+C(y)**t)+t*(2*L(y)+M(y)-
              mp.log(A(y))-2*mp.log(L(y))-mp.log(M(y)))) for y,w in outer)
    lograte=z-3*t-2*mp.log(2)
    print('power',t,'log rate by quadrature',mp.nstr(lograte,80),flush=True)
    row=[r for r in (data/'group-check.txt').read_text(encoding='ascii').splitlines()
         if r.startswith('log rate [')][t-1]
    v=mp.mpf(row.split('[')[1].split(',')[0])
    print('difference from printed lower endpoint',mp.nstr(lograte-v,8),flush=True)
    assert abs(lograte-v)<mp.mpf('1e-75')

if __name__=='__main__':
    sorting()
    mp.dps=125
    inner,outer=gauss(66),gauss(100)
    print('working decimal places',mp.dps,'inner nodes',len(inner),'outer nodes',len(outer))
    for t in (1,2):check(t,inner,outer)
    print('Both direct quadrature comparisons passed.')
