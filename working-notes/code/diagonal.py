"""The u=v=1 variant. Generate a symmetric Bernstein trial pair."""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
from math import comb
import argparse
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import legvander,leggauss

def solve(d,q):
    def v(x):
        return legvander(2*x-1,d)[...,::2]
    t,w=leggauss(q)
    t,w=(t+1)/2,w/2
    x=t[None,:]*(1-t[:,None])
    W=w[None,:]*(1-t[:,None])
    X=v(x)+v(x+t[:,None])
    m=d//2+1
    B=X.reshape(-1,m)
    a=np.zeros(m)
    for k in range(20):
        r=W*np.exp(X@a)
        c=r.sum(axis=1)
        p=r/(1+c[:,None])
        z=np.einsum('ij,ijk->ik',p,X)
        grad=(w@z)
        grad[0]-=1
        if max(abs(grad))<2e-14:break
        hess=B.T@(B*(p*w[:,None]).reshape(-1,1))-z.T@(w[:,None]*z)
        a-=np.linalg.solve(hess,grad)
    else:
        raise ArithmeticError('did not converge')
    val=-1-2*a[0]+2*(w@np.log1p(c))
    A=lambda x:np.exp(v(x)@a)
    def H(s):
        s=np.asarray(s)
        y=(1-s[...,None])*t
        return 1/(1+(1-s)*((A(y)*A(y+s[...,None]))@w))
    return val,A,H,k

def generate(A,H,d,den):
    t=(1-np.cos(np.pi*np.arange(d+1)/d))/2
    B=np.column_stack([comb(d,j)*t**j*(1-t)**(d-j) for j in range(d+1)])
    a=np.linalg.solve(B,A(t))
    h=np.linalg.solve(B,H(t))
    return np.rint(np.column_stack([(a+a[::-1])/2,h])*den).astype(np.int64)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--export',type=Path)
    p.add_argument('--degree',default=16,type=int)
    a=p.parse_args()
    print('d q iterations V exp(V) f(0)')
    for d in (0,2,4,6,8,10,12,16,20):
        q=max(16,d*4)
        val,A,H,k=solve(d,q)
        print('%2d %2d %2d % .15f %.15f %.15f'%(d,q,k,val,np.exp(val),1-H(0)))
    if a.export:
        np.savetxt(a.export,generate(A,H,a.degree,10**10),fmt='%d')

if __name__=='__main__':
    main()

