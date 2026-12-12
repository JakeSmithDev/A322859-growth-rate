"""Test the third-order period formula in Section 28.

Compare the integral to a fourth difference of the full finite
contractions (110),(112), for eight different primitive slopes.
No counts enter this test.
"""
from pathlib import Path
import argparse
import ctypes as ct
import functools
import math
import os
os.environ["OPENBLAS_NUM_THREADS"]="2"
import numpy as np
from slopes import Problem
from correction import coefficient
from spectral import solve,weights

def integral(profile,reverse=False,q=32):
    U,V=profile.u,profile.v
    u,v=(V,U) if reverse else (U,V)
    if v>=2*u:return 0.
    t,w=np.polynomial.legendre.leggauss(q)
    t,w=(t+1)/2,w/2
    def g(x,y):
        if reverse:x,y=y,x
        s=U*y-V*x
        z=s[...,None]
        # All panels X in [0,V], Y=X+s in [0,U].
        c=0.
        for i in range(V):
            for j in range(U):
                left=np.maximum(i,j-z)
                length=np.maximum(0,np.minimum(i+1,j+1-z)-left)
                if not np.any(length):continue
                X=left+length*t
                a=profile.factor(X/V,'x')
                b=profile.factor((X+z)/U,'y')
                c+=length[...,0]*((a*b)@w)/(U*V)
        return profile.factor(x,'x')*profile.factor(y,'y')/(1+c)
    shift=v/(2*u)
    y=(np.arange(2*u-v)[:,None]+t)/(2*u)
    W=g(.5,y)*g(.5,y+shift)*g(0,y)*g(1,y+shift)
    return (W@w).sum()/(2*u)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lib',required=True,type=Path)
    p.add_argument('--axis-test',action='store_true',help='also reproduce the superseded array-axis test')
    p.add_argument('--threads',type=int,default=12)
    p.add_argument('--centers',type=int,nargs='+',default=[60,120,240])
    a=p.parse_args()
    lib=ct.CDLL(str(a.lib.resolve()))
    # Original pilot, a different fit and direct score quadrature.
    A,B,H=weights(20,solve(20,80)[0])
    g=lambda x,y:A(np.zeros_like(y)+x)*B(2*y)*H(2*y-x)
    t,w=np.polynomial.legendre.leggauss(48)
    y=(t+1)/8+np.arange(3)[:,None]/4
    trial=np.sum(w/8*g(.5,y)*g(.5,y+.25)*g(0,y)*g(1,y+.25))
    print('pilot I and I/2',trial,trial/2,flush=True)
    for u,v in [(1,1),(2,1),(3,1),(3,2),(4,3),(5,2),(5,3),(5,4)]:
        d=u*v
        P=Problem(u,v,16,56).newton()
        for ax in ['x','y']:
            z=np.linspace(0,1,60).reshape(3,4,5)
            scalar=np.array([P.factor(x,ax) for x in z.flat]).reshape(z.shape)
            if np.max(np.abs(P.factor(z,ax)-scalar))>2.e-14:raise ArithmeticError('legendre axes')
        if a.axis_test and u<=2:
            correct=P.factor
            def wrong(x,ax):
                panels=P.a[:P.v] if ax=='x' else P.a[P.v:]
                r=np.clip(np.asarray(x)*len(panels),0,len(panels))
                b=np.minimum(r.astype(int),len(panels)-1)
                return np.exp(np.polynomial.legendre.legval(2*(r-b)-1,panels[b].T,tensor=False))
            P.factor=wrong
            try:print('rejected earlier axes',u,v,integral(P),flush=True)
            except ValueError as exc:print('rejected earlier axes',u,v,str(exc),flush=True)
            finally:P.factor=correct
        ir=integral(P)
        ic=integral(P,True)
        pred=((v%2)*u*ir+(u%2)*v*ic)/4
        print('slope',u,v,'d',d,'I_R %.14f I_C %.14f gap %.14f'%(ir,ic,pred),flush=True)
        @functools.lru_cache(None)
        def val(n):
            p=P.finite(n,details=True)
            c=coefficient(n,None,None,lib,a.threads,(u,v),p)[2].sum()
            print('grid',n,'%.16f'%c,flush=True)
            return n*n*c
        # Every slope is checked against direct NumPy pair multiplication.
        val(12)
        for m in a.centers:
            n=max(4*d,round(m/(2*d))*2*d)
            row=[val(n+(i-2)*d) for i in range(5)]
            gap=math.fsum(x*y for x,y in zip([1,-4,6,-4,1],row))/8
            print('center %d difference %+.10f error %+.6g'%(n,gap,gap-pred),flush=True)

if __name__=='__main__':main()
