"""Floating point finite determinant check on the one-parity board."""
import argparse
from pathlib import Path
from math import factorial,log,exp
import json
import numpy as np

def finite(k,data,*,matrices=False):
    i,j=np.ogrid[:k,:2*k]
    s=j-i+k
    x=(np.arange(k)+.5)/k
    y=(np.arange(2*k)+.5)/k
    z=np.arange(-k,2*k)/k
    def trial(key,x):
        return np.polynomial.chebyshev.chebval(2*x-1,[v/data['den'] for v in data[key]])
    A=trial('A',x)
    B=trial('B',np.minimum(y,2-y))
    H=np.r_[trial('L',z[:k]+1),trial('M',z[k:2*k]),trial('L',2-z[2*k:])]
    for it in range(500):
        w=H[s]
        A=k/(w@B)
        B=1/(1+(A@w)/k)
        C=np.bincount(s.ravel(),(A[:,None]*B[None,:]).ravel(),minlength=3*k)
        Z=1/(1+C/k)
        if np.max(abs(H-Z))<2e-15:break
        H=Z
    else:raise ArithmeticError('iteration')
    P=np.r_[A[:,None]*H[s]*B/k,np.tile(B/k,(k,1))]
    E=np.zeros((4*k,3*k))
    E[i,s]=P[:k]
    E[j+2*k,s]=P[:k]
    res=max(np.max(abs(P.sum(a)-1)) for a in (0,1))
    res=max(res,np.max(abs(E[:k].sum(0)+H-1)))
    assert res<1e-12
    M=np.eye(4*k)
    M[:2*k,2*k:]=P
    M[2*k:,:2*k]=P.T
    b=np.r_[np.ones(2*k),-np.ones(2*k)]
    M+=np.outer(b,b)/(4*k)-E@E.T
    if matrices:return A,B,H,P,E,M
    sign,ld=np.linalg.slogdet(M)
    assert sign>0
    C=exp(.5*(log(2)-ld-np.sum(P[:k]**2)))
    rate=exp(-1-2*log(2)-(np.sum(np.log(A))+np.sum(np.log(B))+np.sum(np.log(H)))/k)
    return rate,C,res,H.min()

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--sizes',type=int,nargs='+',default=[8,16,32,64,128,256,512])
    o=p.parse_args()
    base=Path('data')
    data=json.loads((base/'group1.json').read_text(encoding='ascii'))
    alpha=float(next(row.split()[-1] for row in (base/'group-check.txt').read_text().splitlines()
                     if row.startswith('rate rounded ')))
    rho=float(next(row.split()[-1] for row in (base/'edge-check.txt').read_text().splitlines()
                   if row.startswith('rho rounded ')))
    print('k grid rate, constant, residual, smallest vacancy, k^2 times rate error')
    for k in o.sizes:
        r,C,res,v=finite(k,data)
        print(k,'%.14f %.14f %.3e %.12f %.9f'%(r,C,res,v,(r-alpha)*k**2),flush=True)
    print('k one event over alpha^k, conditional over (rho^2/alpha)^k, joint over rho^(2k)')
    for row in (base/'block-stats.txt').read_text(encoding='ascii').splitlines():
        if not row.startswith('k '):continue
        k,m,x,y,z=map(int,row.split()[1::2])
        v=factorial(k)
        one=y/(m*v)/alpha**k
        joint=x/(m*v*v)/rho**(2*k)
        print(k,'%.12f %.12f %.12f'%(one,joint/one,joint))

if __name__=='__main__':main()
