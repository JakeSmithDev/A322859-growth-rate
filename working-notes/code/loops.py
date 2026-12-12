"""Finite determinants for equation (52), independent of the counts.

Outputs of this script are not used for the proved exponential rate.
Run python code/loops.py [--max-n 512] [--counts data/counts.txt]
"""
import os
os.environ["OPENBLAS_NUM_THREADS"]="2"
import math
import argparse
from pathlib import Path
import numpy as np
from spectral import weights,solve

V = -0.2424664741216269144409429092432040892521

def shape(n, A, B, details=False):
    x=(np.arange(n)+.5)/n
    a,b=np.log(A(x)),np.log(B(2*x))
    i,j=np.indices((n,n))
    s=2*j-i+n
    u=np.r_[np.ones(n),-np.ones(n)]/math.sqrt(2*n)
    gauge=np.outer(u,u)
    for _ in range(8):
        ab=np.exp(a[:,None]+b[None,:])/n
        line=np.bincount(s.ravel(),ab.ravel(),minlength=3*n)
        vacancy=1/(1+line)
        P=ab*vacancy[s]
        r=P.sum(axis=1)
        c=P.sum(axis=0)
        E=np.zeros((2*n,3*n))
        E[i,s]=P
        E[n+j,s]=P
        H=np.diag(np.r_[r,c])+gauge-E@E.T
        H[:n,n:]+=P
        H[n:,:n]+=P.T
        err=max(np.abs(r-1).max(),np.abs(c-1).max())
        if err<2e-14:
            break
        delta=np.linalg.solve(H,np.r_[r-1,c-1])
        a-=delta[:n]
        b-=delta[n:]
    else:
        raise ArithmeticError("finite dual solve did not converge")
    sign,logdet=np.linalg.slogdet(H)
    if sign!=1:
        raise ArithmeticError('bad Hessian')
    v=-1+math.fsum(list(np.log1p(line))+list(-a)+list(-b))/n
    norm=float((P*P).sum())
    C=math.exp((math.log(2)-float(logdet)-norm)/2)
    if details:return v,C,P,E
    return v,norm,logdet,C,err

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--max-n',type=int,default=512)
    parser.add_argument('--counts',type=Path)
    args=parser.parse_args()
    A,B,_=weights(16,solve(16,48)[0])
    tab={}
    if args.counts:
        tab=dict(tuple(map(int,x.split())) for x in args.counts.read_text().splitlines() if x.strip())
    print('n  n(Vn-V)  sum_p2  logdet_prime  Cn  Cn*exp(n(Vn-V))  observed  n*log(observed/predicted)')
    sizes=list(range(12,37))+[39,40,49,50,63,64,95,96,127,128,191,192,255,256,383,384,
                               511,512,767,768,1023,1024,1535,1536,2047,2048]
    for n in sizes:
        if n>args.max_n: break
        v,norm,ld,C,err=shape(n,A,B)
        pred=C*math.exp(n*(v-V))
        msg=f'{n:4} {n*(v-V):+.10f} {norm:.10f} {ld:+.10f} {C:.10f} {pred:.10f}'
        if n in tab:
            obs=tab[n]/math.factorial(n)*math.exp(-n*V)
            msg+=f' {obs:.10f} {n*math.log(obs/pred):+.10f}'
        print(msg,flush=True)

if __name__=='__main__':main()
