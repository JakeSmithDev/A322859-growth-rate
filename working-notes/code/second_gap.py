"""Finite determinant test for the second parity gap in Section 29."""
from slopes import Problem
import argparse
import numpy as np
import math

C=1.582273095318854536559
def run(t,n):
    _,_,P,E=t.finite(n,details=True)
    # Cross-check I + K via a cofactor of the matrix with null vector z.
    # The adjugate on the null space equals the pseudodeterminant times z z'.
    H=np.eye(2*n)-E@E.T
    H[n:,:n]+=P.T
    H[:n,n:]+=P
    z=np.r_[np.ones(n),-np.ones(n)]/math.sqrt(2*n)
    err=max(abs((H@z)))
    if err>2e-13:raise ArithmeticError('gauge not null')
    p2=math.fsum((P*P).sum(axis=0))
    R=np.linalg.cholesky(H+np.outer(z,z))
    ld=2*math.fsum(np.log(R.diagonal()))
    # Scaling amplifies cancellation errors by n^2.
    logdiff=.5*(math.log(2)-ld-p2)-math.log(C)
    if n<=132:
        sign,alt=np.linalg.slogdet(H[:-1,:-1])
        if sign!=1 or abs(alt+math.log(2*n)-ld)>5e-11:
            raise ArithmeticError('cofactor check')
    print(f'{n:4d} {p2:.15f} {ld:.15f} {n*n*logdiff:+.12f}',flush=True)
    return n*n*logdiff
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--top',type=int,default=1024)
    args=parser.parse_args()
    t=Problem(2,1,16,56).newton()
    old=None
    print('n  sum P^2  logdet  n^2 log(Cn/C)')
    n=16
    while n<=args.top:
        l,a,r=[run(t,j) for j in (n-1,n,n+1)]
        gap=a-(l+r)/2
        print('gap at',n,f'{gap:.12f}',end='')
        if old is not None:print(f'    after cancelling n^-2   {(4*gap-old)/3:.12f}',end='')
        print(flush=True)
        old=gap
        n*=2
if __name__=='__main__':main()
