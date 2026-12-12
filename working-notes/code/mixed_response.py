"""Polynomial trial and exact residual for the mixed endpoint response.
Requires python-flint. All coefficient and residual arithmetic is rational.
"""
from math import factorial,comb
from functools import lru_cache
from fractions import Fraction as F
from flint import fmpq as Q,fmpq_poly as P,fmpz_mat as Mat,fmpz_poly as PZ
from certify import require,decimal
from edge import powers,bound_abs
from pathlib import Path
import argparse,json

ROOT=Path(__file__).resolve().parents[1]
flip=P([1,-1])
one=P([1])
def rev(p):return p(flip)
def raw(path):return json.loads((ROOT/'data'/path).read_text(encoding='ascii'))
def frac(q):return F(int(q.numerator),int(q.denominator))
def coeff(p):return list(map(int,p.numer().coeffs()))
def bound(p):return bound_abs(coeff(p) or [0])/int(p.denom())
def decode(p,den):return P(powers(p),den)

@lru_cache(None)
def fact(i):return factorial(i)
def corr(p,q):
    if p.is_zero() or q.is_zero():return P([])
    a,b=p.numer(),rev(q).numer()
    z=PZ([x*fact(i) for i,x in enumerate(a.coeffs())])*PZ([x*fact(i) for i,x in enumerate(b.coeffs())])
    # rev(q) can have a different common denominator in a reduced polynomial.
    den=p.denom()*rev(q).denom()
    return rev(P([0]+[Q(x,den*fact(i+1)) for i,x in enumerate(z.coeffs())]))

def proj(a,b,h):
    """Six integrals of a(x)b(z)h(z-x) conditional on a vertex."""
    r,c,s=P([]),[P([]) for _ in b],[P([]) for _ in h]
    for j,p in enumerate(b):
        lo,hi=h[j:j+2]
        r+=rev(corr(p,lo))+corr(hi,p)
        c[j]+=rev(corr(a,rev(hi)))+corr(rev(lo),a)
        s[j]+=rev(corr(p,a))
        s[j+1]+=corr(a,p)
    return [a*r/2]+[p*v for p,v in zip(b,c)]+[p*v/2 for p,v in zip(h,s)]

def multiply(U,V):return [p*q for p,q in zip(U,V)]
def add(*arrays):return [sum(v) for v in zip(*arrays)]
def split(W):return W[0],W[1:3],W[3:]
def integral(p):
    q=p.integral()
    return q(1)-q(0)
def data():
    g=raw('refined.json')
    A,B,L,M=[decode(g[k],g['den']) for k in 'ABLM']
    d=raw('parity.json')
    sol=[]
    for key,sg in (('even',-1),('odd',1)):
        U,V,W=[decode(d[key][k],d['den']) for k in 'UVW']
        sol.append([U,-V,-W,-sg*rev(V)])
    left=[(p+q)/2 for p,q in zip(*sol)]
    right=[(q-p)/2 for p,q in zip(*sol)]
    return (A,[B,rev(B)],[L,M,rev(L)]),left,right

def forcing(g,left,right):
    A,B,H=g
    a,b=left[0],right[0]
    c,d=left[1:],right[1:]
    v=add(proj(A*a*b,B,H),proj(A*a,B,multiply(H,d)),
          proj(A*b,B,multiply(H,c)),proj(A,B,multiply(H,multiply(c,d))))
    for side,r in enumerate([right,left]):
        for j,z in enumerate(B):
            k=j+1-side
            l=A(side)*z*H[k]*(r[0](side)+r[1+k])
            v[j+1]+=2*l
            v[3+k]+=l
    for k in range(3):v[3+k]+=H[k]*c[k]*d[k]
    return [-x for x in v]

def apply(g,t):
    A,B,H=g
    X,Y,D=split(t)
    gauge=(integral(X)-sum(map(integral,Y))/2)/2
    f=proj(A*X,B,H)
    h=proj(A,multiply(B,Y),H)
    v=proj(A,B,multiply(H,D))
    return [X+h[0]+v[0]+gauge]+[t[i]+f[i]+v[i]-gauge for i in (1,2)]+[t[i]+f[i]+h[i] for i in (3,4,5)]

def generate(d,places,g,rhs,op=apply):
    S=10**places
    n=max(3*26+2*32+1,3*26+d+1,max(p.degree() for p in rhs))
    matrix=Mat([[(comb(2*j,i+j)<<(2*(n-j)+int(i>0))) if i<=j else 0
                 for j in range(n+1)] for i in range(d+1)])
    basis=[PZ([1]),PZ([-1,2])]
    while len(basis)<=d:basis.append(2*basis[-1]*basis[1]-basis[-2])
    to_power=Mat([[b[i] for b in basis] for i in range(d+1)])
    def rounded(p):
        z=p.numer().coeffs()
        require(len(z)<=n+1,'projector size')
        m=p.denom()<<(2*n)
        out=(matrix*Mat(n+1,1,z+[0]*(n+1-len(z)))).entries()
        return [int((x*S+m//2)//m) for x in out]
    t=[P([])]*6
    prev=[[0]*(d+1)]*6
    for it in range(1,801):
        rows=[rounded(z+(y-x)/2) for z,y,x in zip(t,rhs,op(g,t))]
        diff=max(abs(x-y) for f,r in zip(prev,rows) for x,y in zip(f,r))
        if it==1 or it%100==0:print('cycle',it,'change',diff,flush=True)
        if diff<=10:break
        t=[P((to_power*Mat(d+1,1,p)).entries(),S) for p in rows]
        prev=rows
    else:raise ArithmeticError('trial did not stabilize')
    print('degree',d,'decimal scale',places,'steps',it,'last change',diff)
    return {'den':S,'coefficients':rows}

def read_t(t):
    require(len(t['coefficients'])==6,'six panels')
    return [decode(a,t['den']) for a in t['coefficients']]

def verify(trial,show=True):
    g,left,right=data()
    rhs=forcing(g,left,right)
    t=read_t(trial)
    err=[bound(x-y) for x,y in zip(rhs,apply(g,t))]
    answers=[max(map(bound,a)) for a in [left,right,t,rhs]]
    if show:
        print('bounds left, right, second, forcing',*(decimal(x,14,True) for x in answers))
        print('residual bounds by panel')
        for n,r in zip(['row','column 0','column 1','score -1','score 0','score 1'],err):
            print(n,decimal(r,34,True))
    require(max(err)<F(1,10**15),'mixed response')
    return err,answers

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--degree',type=int,default=36)
    p.add_argument('--places',type=int,default=34)
    p.add_argument('--export',type=Path)
    p.add_argument('--file',type=Path,default=ROOT/'data/mixed.json')
    args=p.parse_args()
    g,l,r=data()
    if args.export:
        trial=generate(args.degree,args.places,g,forcing(g,l,r))
        args.export.write_text(json.dumps(trial,indent=1)+'\n',encoding='ascii')
    else:
        trial=json.loads(args.file.read_text(encoding='ascii'))
    verify(trial)
if __name__=='__main__':main()
