"""Verify the continuum inverse trials by exact polynomial arithmetic.

A = I+K with K the piecewise polynomial kernel. The trial for the
kernel of A^{-1}-I is R. Test R+K+K*R on both triangles.
"""
from math import lcm,comb,isqrt
from fractions import Fraction as F
from functools import lru_cache
from time import perf_counter
from pathlib import Path
import json
from flint import fmpz_mat
from fredholm import plus,Trial,transfer,lags
from green import ROOT,kernel,weights,types,conversion,moment
from certify import require,decimal
import argparse

def reverse_piece(R,weights):
    # multiply by 2 so the output has no fractional coefficients
    return {(j,i):{(b,a):z*weights[i]*2//weights[j] for (a,b),z in p.items()}
            for (i,j),p in R.items()}
def scale(K,c):
    return {u:{a:c*v for a,v in w.items()} for u,w in K.items()}
def matrix(K,d,m):
    A=fmpz_mat((m+1)*d,(m+1)*d)
    for (i,j),p in K.items():
        for (a,b),x in p.items():A[a*d+i,b*d+j]=x
    return A
def pad(A,n,m):
    require(A.nrows()<=n and A.ncols()<=m,'pad to smaller size')
    Z=fmpz_mat(n,m)
    for i,row in enumerate(A.tolist()):
        for j,v in enumerate(row):
            if v:Z[i,j]=v
    return Z

def residual(K,V,W,B,C,d,D,S,m,n):
    # W upper, K lower, V=K-W. B upper, C lower difference.
    # Products use the integration denominators up to m+n+1.
    top=m+n+1
    L=lcm(*range(1,top+1))
    H=fmpz_mat((m+1)*d,(n+1)*d)
    for a in range(m+1):
        for b in range(n+1):
            for i in range(d):H[d*a+i,d*b+i]=L//(a+b+1)
    O=(top+1)*d
    Wm,Vm=matrix(W,d,m),matrix(V,d,m)
    Bm,Cm=matrix(B,d,n),matrix(C,d,n)
    total=Wm*H*(Bm+Cm)
    J=fmpz_mat(transfer(lags(V,d),d,1,n,top)[0])
    CT={(j,i):{(b,a):x for (a,b),x in p.items()} for (i,j),p in C.items()}
    I=fmpz_mat(transfer(lags(CT,d),d,1,m,top)[0])
    for above in (True,False):
        W0=Wm if above else Wm+Vm
        B0=Bm if above else Bm+Cm
        A=pad(total,O,O)+(pad(W0,O,O)*S+pad(B0,O,O)*D)*L
        A+=pad(J*B0,O,O)-pad(W0*I.transpose(),O,O)
        yield above,A,D*S*L

def upper_sqrt(num,den,places=35):
    require(num>=0 and den>0,'norm square')
    if num==0:return F(0)
    scale=10**places
    return F(isqrt((int(num)*scale**2)//int(den))+1,scale)

@lru_cache(None)
def quadratics(m):
    D=lcm(*range(1,2*m+3))
    return (D,*(fmpz_mat([[D//(a+b+r) for b in range(m+1)] for a in range(m+1)])
                for r in (1,2)))
def tri_norm(P,m,S):
    # Codes use powers t^i w^j on 0<=t<=w<=1.
    if not P:return F(0)
    m=min(m,max(i+j for i,j in P))
    D,X,Y=quadratics(m)
    R=fmpz_mat(m+1,m+1)
    for (i,j),v in P.items():R[i,i+j]=v
    U=X*R*Y
    ss=sum(int(v)*int(U[i,i+j]) for (i,j),v in P.items())
    # Bound by C_m * normalized L^2 on the triangle.
    return upper_sqrt(2*ss,(S*D)**2)*comb(m+2,2)

def get_trials(raw,name,sign):
    d=len(types(name))
    m=raw['degree']
    rows=raw[name+str(sign)]
    pairs=[(i,k-i) for k in range(m+1) for i in range(k+1)]
    require(len(rows)==len(pairs) and all(len(row)==d*d and all(type(x) is int for x in row)
                                          for row in rows),'shape')
    R={(i,j):{pair:r[i*d+j] for pair,r in zip(pairs,rows) if r[i*d+j]}
        for i in range(d) for j in range(d)}
    B=scale(R,2)
    Bt=reverse_piece(R,weights(name))
    C={a:plus(Bt[a],B[a],-1) for a in B}
    return B,C,2*raw['scale']

def verify(trial,raw,name,sign):
    start=perf_counter()
    d,W,V=kernel(trial,name,sign)
    B,C,S=get_trials(raw,name,sign)
    n=raw['degree']
    # Pad K in total degree to ensure the full products fit.
    m=max(max((a+b for p in K.values() for a,b in p),default=0) for K in (W,V))
    D=trial.norm
    w=weights(name)
    K={ij:plus(W[ij],V[ij]) for ij in W}
    check=reverse_piece(W,w)
    require(all(plus(check[ij],K[ij],-2)=={} for ij in W),'K symmetry')
    for above,A,den in residual(K,V,W,B,C,d,D,S,m,n):
        P={(i,j):{} for i in range(d) for j in range(d)}
        deg=m+n+1
        for x,row in enumerate(A.tolist()):
            a,i=divmod(x,d)
            for y,v in enumerate(row):
                if v:
                    b,j=divmod(y,d)
                    require(a+b<=deg,'residual degree')
                    P[i,j][(a,b) if above else (b,a)]=int(v)
        val=max(tri_norm(p,deg,den) for p in P.values())
        print(name,'sign',sign,'t<w' if above else 't>w','degree',deg,
              'sup residual <=',decimal(val,27,True),'seconds %.3f'%(perf_counter()-start),flush=True)
        yield val

def main():
    p=argparse.ArgumentParser()
    p.add_argument('path',nargs='?',type=Path,default=ROOT/'data/green.json')
    p.add_argument('--which',nargs='+',default=['base','full','diff'])
    o=p.parse_args()
    source=Trial(ROOT/'data/refined.json')
    raw=json.loads(o.path.read_text(encoding='ascii'))
    print('trial degree',raw['degree'])
    bound=F(0)
    for name in o.which:
        for sign in (1,-1):
            bound=max(bound,*verify(source,raw,name,sign))
    print('max residual <=',decimal(bound,27,True))
if __name__=='__main__':main()
