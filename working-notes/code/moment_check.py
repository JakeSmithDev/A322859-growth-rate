"""Convert exact marks and moments to comparable quantities; solve (B.3)
on the same sequence of grids used for the finite variational problem.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='3'
from pathlib import Path
from fractions import Fraction as F
import argparse,math
import numpy as np
from loops import shape
from spectral import weights,solve

def grid(A,B,n):
    v,C,p,E=shape(n,A,B,details=True)
    x=(np.arange(n)+.5)/n-.5
    test=x[:,None]*x[None,:]
    prod=p*test
    s=2*np.arange(n)[None,:]-np.arange(n)[:,None]+n
    occ=np.bincount(s.ravel(),p.ravel(),minlength=3*n)
    t=np.bincount(s.ravel(),prod.ravel(),minlength=3*n)
    b=np.r_[prod.sum(axis=1),prod.sum(axis=0)]-E@t
    z=np.r_[np.ones(n),-np.ones(n)]/math.sqrt(2*n)
    H=np.eye(2*n)-E@E.T+np.outer(z,z)
    H[:n,n:]+=p
    H[n:,:n]+=p.T
    w=np.linalg.solve(H,-b)
    mu=prod.sum()/n
    var=((prod*test).sum()-t@t+w@b)/n
    # Evaluate the minimized expression itself, without expanding.
    W=test+w[:n,None]+w[None,n:]
    scores=np.bincount(s.ravel(),(p*W).ravel(),minlength=3*n)
    check=((p*W**2).sum()-scores@scores)/n
    if abs(check-var)>1e-12:raise ArithmeticError('variance minimization')
    return mu,var,n*p[0,0],n*p[0,n-1],float(occ.max())

def convert(row):
    n,a,corner,pair,central,v1,v2,v3,v4=map(int,row.split())
    u,s,t,r=[F(v,a) for v in (v1,v2,v3,v4)]
    rawvar=s-u*u
    mean=(u-F(n*(n-1)**2,4))/n**3
    variance=rawvar/n**5
    skew=float(t-3*s*u+2*u**3)/float(rawvar)**1.5
    kurt=(r-4*t*u+6*s*u**2-3*u**4)/rawvar**2
    return [n,mean,variance,skew,kurt,F(n*corner,a),F(n*n*pair,a),F(central,a)]

def main():
    o=argparse.ArgumentParser()
    o.add_argument('--file',type=Path,default=Path('data/moments.txt'))
    o.add_argument('--max-grid',type=int,default=1024)
    args=o.parse_args()
    print('n mean_per_point variance_scaled skew kurtosis nPr_corner n^2Pr_pair Pr_central',flush=True)
    for row in args.file.read_text().splitlines()[1:]:
        n,*out=convert(row)
        print(n,' '.join('%.10f'%float(x) for x in out),flush=True)
    print('grid n  mean  variance  min_corner  max_corner  score_max',flush=True)
    A,B,_=weights(16,solve(16,48)[0])
    for n in (15,16,21,22,31,32,63,64,127,128,255,256,511,512,1023,1024,2047,2048):
        if n>args.max_grid:break
        print(n,' '.join('%.12f'%x for x in grid(A,B,n)),flush=True)
if __name__=='__main__':main()
