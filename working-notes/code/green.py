"""Generate rational polynomial trials for the two continuum inverses.

This is a proposal generator. All validation, including coefficient/tail
tests, is performed independently by green_check.py. The stored outputs
are ordinary monomials in t,w on the triangle 0 < t < w < 1. See the
study for the reflection and parity decompositions and normalization.
"""
from pathlib import Path
import os
os.environ['OPENBLAS_NUM_THREADS']='2'
import numpy as np
from flint import fmpz_mat
from math import lcm,comb,factorial
from functools import lru_cache
from time import perf_counter
import json
import argparse
from fredholm import Trial,forward,lags,transfer,plus
from certify import require

ROOT=Path(__file__).resolve().parents[1]
def types(which):
    return ['r','c0','c1','s-1','s0','s1'] if which=='full' else (
           ['r','s-1','s0','s1'] if which=='diff' else ['r','c0','c1'])
def weights(which):
    return [1 if x[0]=='c' else 2 for x in types(which)]

def kernel(trial,which,sign):
    N,W,V=trial.kernel(which=='diff',sign)
    u=weights(which)
    d=len(u)
    if which=='base':
        # Remove ww^T after restriction to the two coordinate blocks.
        W={(i,j):plus(W[i,j],{(0,0):trial.norm*u[j]//4 if sign==1 else 0},-1)
           for i in range(d) for j in range(d)}
        V={(i,j):V[i,j] for i,j in W}
    else:
        require(N==d,'wrong kernel size')
    return d,W,V

def powers(m,d,K):
    N=d*(1+m)
    out=[[0]*N for _ in range(N)]
    for (i,j),p in K.items():
        for (a,b),k in p.items():out[a*d+i][b*d+j]=k
    return fmpz_mat(out)

def rounded(A,T):
    return fmpz_mat([[(int(v)+T//2)//T for v in row] for row in A.tolist()])

def ident(n,S=1):
    A=fmpz_mat(n,n)
    for j in range(n):A[j,j]=S
    return A

def lift(trial,which,sign,degree,prec):
    d,W,V=kernel(trial,which,sign)
    return lift_polynomial(d,W,V,weights(which),trial.m,trial.norm,degree,prec)

def lift_polynomial(d,W,V,w,m,norm,degree,prec):
    """Trial inverse minus identity above the diagonal, with type weights w."""
    N=d*(m+1)
    require(degree>=m,'low initial degree')
    S=10**prec
    A,T=transfer(lags(V,d),d,norm,degree,degree)
    Y=fmpz_mat(forward(A,d,N,T,degree,S))
    L=lcm(*range(1,degree+m+2))
    integral=[[0]*(d*(degree+1)) for _ in range(N)]
    for i in range(N):
        for j in range(degree+1):
            integral[i][d*j+i%d]=L//(i//d+j+1)
    C=rounded(fmpz_mat(integral)*Y,L)
    B0=rounded(powers(m,d,W)*S,norm)
    V0=rounded(powers(m,d,V)*S,norm)
    mm=lambda M,N:rounded(M*N,S)
    I=ident(N,S)
    D=I+mm(B0,C)
    # Start with a double inverse and iterate before rounding.
    approx=np.array(D.tolist(),dtype=np.float64)/float(S)
    warm=np.linalg.inv(approx)
    Inv=fmpz_mat([[round(float(x)*S) for x in r] for r in warm])
    for _ in range(3):
        Inv=mm(Inv,2*I-mm(D,Inv))
    err=mm(Inv,D)-I
    require(max(abs(int(x)) for r in err.tolist() for x in r)<S//10**(prec//2),
            'initial inverse inaccurate')
    tmp=mm(mm(Inv,B0),mm(C,V0)-I)
    Ystar=fmpz_mat([[(int(c)*w[j%d]//w[i%d]) for j,c in enumerate(row)]
                    for i,row in enumerate(Y.transpose().tolist())])
    projection=mm(mm(Y,tmp),Ystar)
    return projection.tolist()

# Legendre in t/w and shifted Jacobi in w, orthogonal on t<=w.
def shifted(p,h):
    # w^(-h) / p! * d^p/dw^p [w^(p+h) (w-1)^p].
    return [(-1)**(p-i)*comb(p,i)*comb(p+h+i,p) for i in range(p+1)]

@lru_cache(None)
def moment(n,p,h,L):
    # L * int_0^1 w^(n+h) J_p(w) dw
    if n<p:return 0
    x=factorial(n)*factorial(n+h)*L
    y=factorial(n-p)*factorial(n+h+p+1)
    b,r=divmod(x,y)
    require(r==0,'moment denominator')
    return b

@lru_cache(None)
def conversion(degree):
    pairs=[(i,j-i) for j in range(degree+1) for i in range(j+1)]
    out=[]
    for a,b in pairs:
        P=shifted(a,0)
        Q=shifted(b,2*a+1)
        out.append([P[i]*Q[i+j-a] if i<=a and a<=i+j<=a+b else 0 for i,j in pairs])
    return pairs,fmpz_mat(out).transpose()

def project(full,d,m,degree,S,scale):
    # First transform t^i w^j = x^i w^(i+j) for t=x*w.
    # On the full square retain modes of total degree <=degree on t<=w.
    L=lcm(*range(1,2*m+degree+4))
    M=fmpz_mat([[moment(i,a,0,L) for i in range(m+1)] for a in range(degree+1)])
    layout=[[0]*((2*m+1)*d*d) for _ in range(m+1)]
    for i in range(m+1):
        for j in range(m+1):
            for u in range(d):
                start=((i+j)*d+u)*d
                layout[i][start:start+d]=full[d*i+u][d*j:d*(j+1)]
    middle=(M*fmpz_mat(layout)).tolist()
    modes={}
    for a,row in enumerate(middle):
        prod=fmpz_mat([row[k*d*d:(k+1)*d*d] for k in range(a,2*m+1)])
        MAT=fmpz_mat([[moment(k-a,b,2*a+1,L) for k in range(a,2*m+1)]
                      for b in range(degree+1-a)])
        for b,r in enumerate((MAT*prod).tolist()):
            modes[a,b]=[(2*a+1)*(2*a+2*b+2)*x for x in r]
    pairs,power=conversion(degree)
    P=power*fmpz_mat([modes[t] for t in pairs])
    out=rounded(P*scale,L*L*S)
    return [[int(v) for v in row] for row in out.tolist()]

def generate(trial,which,sign,opt):
    start=perf_counter()
    d=len(types(which))
    Y=lift(trial,which,sign,opt.degree,opt.prec)
    print('kernel',which,sign,'lift max coefficient %.4g'%(max(abs(int(x)) for row in Y for x in row)/10**opt.prec),
          'seconds %.3f'%(perf_counter()-start),flush=True)
    trial=project(Y,d,opt.degree,opt.target,10**opt.prec,10**opt.digits)
    print('  trial max coefficient %.4g'%(max(abs(int(x)) for row in trial for x in row)/10**opt.digits),
          'total seconds %.3f'%(perf_counter()-start),flush=True)
    return trial

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--degree',type=int,default=88)
    p.add_argument('--prec',type=int,default=56)
    p.add_argument('--target',type=int,default=20)
    p.add_argument('--digits',type=int,default=34)
    p.add_argument('--export',type=Path,required=True)
    p.add_argument('--which',nargs='+',default=['base','full','diff'])
    p.add_argument('--trial',type=Path,default=ROOT/'data/refined.json')
    o=p.parse_args()
    print('lift',o.degree,'precision',o.prec,'target',o.target,'digits',o.digits)
    trial=Trial(o.trial)
    result={'degree':o.target,'scale':10**o.digits}
    for mode in o.which:
        for sign in [1,-1]:
            result[mode+str(sign)]=generate(trial,mode,sign,o)
            o.export.write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='ascii')
if __name__=='__main__':main()
