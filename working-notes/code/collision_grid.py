"""Independent finite differences of the perturbed discrete determinant.
No polynomial trials, inverse kernels or counting data are used.
The test uses only weight w for doubles, zero for higher repeats.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='4'
import numpy as np
import math
import argparse

def solve(n,w,start):
    i,j=np.indices((n,n))
    k=2*j-i+n
    u=np.r_[np.ones(n),-np.ones(n)]/math.sqrt(2*n)
    gauge=np.outer(u,u)
    a,b=start[:n].copy(),start[n:].copy()
    for _ in range(20):
        base=np.exp(a[:,None]+b)/n
        c=np.bincount(k.ravel(),base.ravel(),minlength=3*n)
        U=1+c+w*c*c/2
        h=(1+w*c)/U
        P=base*h[k]
        gamma=1-w/(U*h*h)
        E=np.zeros((2*n,3*n))
        E[i,k]=P
        E[n+j,k]=P
        r=np.r_[P.sum(axis=1),P.sum(axis=0)]
        H=np.diag(r)+gauge-(E*gamma)@E.T
        H[:n,n:]+=P
        H[n:,:n]+=P.T
        if np.max(np.abs(r-1))<4.e-14:break
        d=np.linalg.solve(H,r-1)
        a-=d[:n]
        b-=d[n:]
    else:
        raise ArithmeticError('Newton solve')
    sign,logdet=np.linalg.slogdet(H)
    if sign!=1:raise ArithmeticError('negative determinant')
    v=-1+math.fsum([*np.log(U),*(-a),*(-b)])/n
    logC=(math.log(2)-logdet-(P*P*gamma[k]).sum())/2
    return np.array([v,logC]),np.r_[a,b]

def estimate(n):
    d,logs=solve(n,0.,np.full(2*n,.25))
    def diff(h):
        a,b=[solve(n,x,logs)[0] for x in (h,-h)]
        return np.array([(a[0]-b[0])/(2*h),(a[0]-d[0]+b[0]-d[0])/h**2,(a[1]-b[1])/(2*h)])
    return (4*diff(.001)-diff(.002))/3

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--sizes',nargs='+',type=int,default=[15,16,31,32,63,64,127,128,255,256,511,512])
    o=p.parse_args()
    print('n Vprime Vdoubleprime (log C)prime')
    for n in o.sizes:print(n,*['%.10f'%x for x in estimate(n)],flush=True)
if __name__=='__main__':main()
