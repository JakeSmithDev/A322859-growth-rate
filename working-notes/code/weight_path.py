"""Compute (367) along two paths starting at the unrestricted model.
No count data or fitted constants required. Uses Gauss integration for
the two spatial variables and for the weight parameter. NumPy only.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
from math import factorial
import argparse
import numpy as np
from numpy.polynomial.legendre import leggauss
from spectral import quadrature

def params(name,x,limit=32):
    # Columns for derivatives U,U_c,U_cc,U_tau,U_{tau,tau},U_{c,tau},U_x.
    j=np.arange(limit+3,dtype=int)
    if name=='X':
        D=j*(j-1)//2
    elif name=='Y':
        D=np.maximum(j-1,0)
    else:raise ValueError(name)
    b=x**D
    w=D*b
    z=D*x**np.maximum(0,D-1)
    return np.array([b[0:-2],b[1:-1],b[2:],w[0:-2],(D*w)[0:-2],w[1:-1],z[0:-2]]).T/np.array(
                  [float(factorial(k)) for k in range(limit+1)],dtype=float)[:,None]

def quantities(coeff,panels,d,pars):
    val=-1.-coeff[d//2]
    grad=np.zeros_like(coeff)
    grad[d//2]=-1.
    mixed=np.zeros_like(coeff)
    hess=np.zeros((len(coeff),len(coeff)))
    response=np.zeros(3)
    for w,W,X in panels:
        V=W*np.exp(X@coeff)
        c=V.sum(axis=1)
        mon=np.cumprod(np.c_[np.ones_like(c),np.broadcast_to(c[:,None],(len(c),len(pars)-1))],axis=1)
        U,D,D2,T,T2,DT,DX=(mon@pars).T
        h=D/U
        gamma=1-D2/(U*h*h)
        mean=T/U
        var=T2/U-mean**2
        q=DT/D-mean
        val+=w@np.log(U)
        p=V*h[:,None]
        u=np.einsum('ij,ijk->ik',p,X)
        grad+=w@u
        A=X.reshape(-1,len(coeff))
        hess+=A.T@(A*(w[:,None]*p).reshape(-1,1))-u.T@((w*gamma)[:,None]*u)
        mixed+=(w*q)@u
        response+=np.array([mean,var,DX/U])@w
    return val,grad,hess,mixed,response

def solve(name,x,d,panels):
    p=params(name,float(x))
    c=np.zeros(d//2+d+1)
    for k in range(20):
        val,grad,H,z,u=quantities(c,panels,d,p)
        err=max(abs(grad))
        if err<2e-14:
            u[1]-=z@np.linalg.solve(H,z)
            assert abs(u[0]-x*u[2])<3.e-14
            return np.array([val,*u,err])
        c-=np.linalg.solve(H,grad)
    raise ArithmeticError('no convergence')

def samples():
    d=14
    P=quadrature(d,42)
    print('stat weight V t variance t_over_weight worst_stationarity_residual')
    for name in 'XY':
        for x in np.linspace(0.,1.,17):
            z=solve(name,x,d,P)
            print(name,format(x,'.4f'),*('%.15f'%u for u in z[:-1]),'%.3g'%z[-1])
        u=solve(name,1.,d,P)
        if name=='X':
            assert abs(u[1]-5/24)<5.e-14 and abs(u[2]-623/2880)<5.e-14
        else:assert abs(u[1]-2+3*np.exp(-.5))<5.e-14

def integrate(d,q,nodes):
    P=quadrature(d,q)
    for m in nodes:
        r,w=leggauss(m)
        for name in 'XY':
            z=np.array([solve(name,(x+1)/2,d,P) for x in r])
            v=-(w@z[:,3])/2
            print(name,d,q,m,'%.16f'%v,'%.16f'%np.exp(v),'%.3g'%max(z[:,4]),flush=True)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--profile',action='store_true')
    o=parser.parse_args()
    if o.profile:samples()
    print('stat degree board_order weight_order log_rate exp_log_rate worst_stationarity_residual')
    for d,q in [(4,20),(8,26),(14,42)]:integrate(d,q,[4,8,12,16,24,32])
if __name__=='__main__':main()
