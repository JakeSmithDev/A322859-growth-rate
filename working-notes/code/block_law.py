"""Limit-law diagnostics for the parity split. NumPy only.

Compute a real Schur complement from the density, diagonalize its centered
part, and integrate the Gaussian inversion formula. The finite table is
read only for the comparison, after obtaining all asymptotic predictions.
These tests use ordinary binary64 arithmetic, not interval arithmetic.
"""
from pathlib import Path
import argparse
import json
import math
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','6')
import numpy as np
from numpy.polynomial.chebyshev import chebval

DATA=Path(__file__).resolve().parents[1]/'data'
TRIAL=json.loads((DATA/'edge.json').read_text(encoding='ascii'))
C=1.58227309531885453656

def val(key,x):
    return chebval(2*x-1,[c/TRIAL['den'] for c in TRIAL[key][:45]])

def matrix(n):
    x=(np.arange(n)+.5)/n
    y=(np.arange(2*n)+.5)/(2*n)
    s=np.arange(3*n)/n-1
    v=np.minimum(s,1-s)
    H=np.where(v<0,val('L',np.clip(1+v,0,1)),val('M',np.clip(s,0,1)))
    B=val('B',2*np.minimum(y,1-y))
    i=np.arange(n)[:,None]
    j=np.arange(2*n)[None,:]
    g=val('A',x)[:,None]*B[None,:]*H[n+j-i]
    S=np.zeros((n,3*n))
    S[i,n+j-i]=g/(2*n)
    T=np.zeros((2*n,3*n))
    T[j,n+j-i]=g/(math.sqrt(2)*n)
    X=S@S.T
    A=g/(math.sqrt(2)*n)-S@T.T
    K=T@T.T+A.T@np.linalg.solve(np.eye(n)-X,A)
    # Project onto constants and their orthogonal complement separately.
    error=np.abs(K.sum(axis=1)-1).max()
    K=(K+K.T)/2
    a=K.mean(axis=1)
    K+=a.mean()-a[:,None]-a[None,:]
    b=np.log(B)
    b-=b.mean()
    vb=b@b/(4*n)
    vvalid=vb-b@K@b/(4*n)
    # Integral of the variance of the cumulative imbalance.
    w=2/3-4*((1-np.maximum(y[:,None],y[None,:]))*K).sum()/(2*n)
    w+=4*np.trace(K)/(6*(2*n)**2)
    mu=np.linalg.eigvalsh(K)[::-1]
    assert abs(mu[-1])<1e-10 and 0<mu[-2] and mu[0]<1
    mu=mu[:-1]
    eig=np.linalg.eigvalsh(X)
    he=-np.sum(np.log1p(-eig)+eig)
    return mu,he,vb,vvalid,w,error

def inversion(weights,threshold,end,step,order):
    # CDF at threshold using the integrated characteristic function.
    u,w=np.polynomial.legendre.leggauss(order)
    t=((np.arange(0,end,step)[:,None]+step*(1+u)/2)).ravel()
    ww=np.tile(w*step/2,len(t)//len(w))
    ans=0.
    for j in range(0,len(t),256):
        y=t[j:j+256]
        z=2*y[:,None]*weights[None,:]
        r=np.exp(-.25*np.log1p(z*z).sum(axis=1))
        h=.5*np.arctan(z).sum(axis=1)-threshold*y
        ans+=np.sum(ww[j:j+256]*r*np.sin(h)/y)
    # Use only eight largest factors in the elementary absolute tail bound.
    k=min(8,len(weights))
    tail=(2/(math.pi*k))*np.prod(2*end*weights[:k])**(-.5)
    return .5-ans/math.pi,tail

def values(m,detail=False):
    mu,he,vb,vvalid,w,e=matrix(m)
    lam=mu/(1-mu)
    a=-.5*np.log1p(-mu).sum()
    start=.5*(math.log(C)+a)
    kl=a-.5*mu.sum()
    rev=.5*lam.sum()-a
    square=math.exp(-.5*np.log1p(-mu**2).sum())
    cdf=lambda k,end,step,q:inversion(k,2*a,end,step,q)
    tests=[(512,4,16)]
    if detail:
        tests=[(64,4,16),(128,4,16),(256,4,16),(512,4,16),(1024,2,20)]
    print('m',m,'row sum error',format(e,'.8g'))
    print('mu largest',*(f'{x:.12f}' for x in mu[:10]))
    print('mu sums 1 through 6',*(f'{sum(mu**j):.13f}' for j in range(1,7)))
    for end,step,q in tests:
        p,t1=cdf(mu,end,step,q)
        z,t2=cdf(lam,end,step,q)
        print('integration',end,step,q,'cdf_v %.14f cdf_u %.14f tv %.14f tail8 %.6g'%(p,z,p-z,t1+t2))
    print('B0 %.14f from_X %.14f E0 %.14f C0 %.14f'%(math.exp(a),C*math.exp(-he),he,math.exp(start)))
    z=np.array([start-lam.sum()/4, vb, np.sum(lam**2)/8, w,vvalid,
                p-z,kl,rev,square,start-mu.sum()/4])
    print('limits',m,*(f'{r:.13f}' for r in z),flush=True)
    return z

def finite():
    print('k, exact total a(2k), followed by finite statistics in the same order')
    for line in (DATA/'block-stats.txt').read_text(encoding='utf8').splitlines():
        w=line.split()
        if w[:1]==['k']:
            k=int(w[1]); total=int(w[5])
        if w[:2]==['raw','averages']:
            vals=list(map(float,w[2:]))
            assert len(vals)==21
            x=vals[1]
            # log likelihood = X+Y - log(P(2k)/rho^(2k)).
            v=-.24246647412162691444
            reverse=math.log(total)-math.log(math.factorial(2*k))-2*k*v-2*x
            data=[x,vals[5]/k,vals[7]-x*x,vals[12],vals[13]/k,
                  vals[15],vals[16],reverse,vals[14],vals[17]]
            print('observed',k,total,*(f'{r:.11f}' for r in data))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--grids',nargs='+',type=int,default=[40,80,160,320,640,1280])
    o=p.parse_args()
    print('E_X VarU/k Var(X+U) Ev_W Ev_U2/k TV KL_VU KL_UV E_R2 Ev_X')
    prev=None
    for m in o.grids:
        z=values(m,m==o.grids[-1])
        if prev is not None:
            print('two grid',m,*(f'{r:.13f}' for r in (m*m*z-n*n*prev)/(m*m-n*n)),flush=True)
        prev=z
        n=m
    finite()

if __name__=='__main__':main()
