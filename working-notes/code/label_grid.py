"""Independent finite-grid estimates of score interactions. Floating point."""
import os
os.environ['OPENBLAS_NUM_THREADS']='3'
import math
import argparse
import numpy as np
from loops import shape


def grid(n):
    # Initialize with the uniform product, avoiding stored continuum trials.
    _,_,P,E=shape(n,np.ones_like,np.ones_like,details=True)
    h=1-E[:n].sum(axis=0)
    z=np.r_[np.ones(n),-np.ones(n)]/math.sqrt(2*n)
    M=np.eye(2*n)+np.outer(z,z)-E@E.T
    M[:n,n:]+=P
    M[n:,:n]+=P.T
    m=n//2
    d=math.isqrt(n)
    # Indices here include the shift n to start at score -n.
    middle=(3*n-1)/2
    centers=[n+2*i-(n%2) for i in range((m-d)//2,(m-d)//2+d)]
    mixed=list(range((3*n-d)//2,(3*n-d)//2+d))
    first=int(middle)
    pairs=[(first-1,first+1),(first,first+1),
           (n,2*n-(n%2)),(n,2*n-1+n%2),
           (m,3*n-1-m+1-n%2),(m,3*n-1-m+n%2)]
    terms=[q for pair in pairs for q in pair]+centers+mixed
    A=E[:,terms]
    J=n*(A.T@np.linalg.solve(M,A))
    assert np.max(abs(J-J.T))<1e-9
    covariance=[-J[2*i,2*i+1]*h[s]*h[t] for i,(s,t) in enumerate(pairs)]
    same=J[len(pairs)*2:len(pairs)*2+d,len(pairs)*2:len(pairs)*2+d]
    # Use log ratios for d simultaneous vacancies and the two individual kernels.
    result=[J[0,1],J[2,3],*covariance,
            np.exp(-same.sum()/(2*n)),np.exp(-J[-d:,-d:].sum()/(2*n))]
    assert min(h)>0 and max(h)<=1
    return result


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--max-grid',type=int,default=1024)
    a=cli.parse_args()
    print('n J_center_same J_center_opposite '+
          'nCov(center_same center_opposite at0_1_same at0_1_opposite at-1/2_3/2_same at-1/2_3/2_opposite) '+
          'vacancy_ratio_quadratic_same vacancy_ratio_quadratic_mixed',flush=True)
    for n in [16,20,22,31,32,63,64,127,128,255,256,511,512,1023,1024,2047,2048]:
        if n>a.max_grid:break
        print(n,*['%.12f'%v for v in grid(n)],flush=True)


if __name__=='__main__':main()
