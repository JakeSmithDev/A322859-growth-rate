"""Exact range check of both triangles of the refined trial, using integers.

The true optimizer is enclosed using the analytic stability estimates in
the manuscript. This script computes bounds for the trial itself.
"""
import argparse
from fractions import Fraction as F
from math import comb,lcm
from pathlib import Path
import json
from certify import interval,cheb,rev,show

def homogeneous(p):
    d=lcm(*(a.denominator for a in p))
    return [int(a*d) for a in p],d

def inverse_weights(D,m):
    # Columns convert powers to Bernstein coefficients with a common denominator.
    W=lcm(*(comb(D,j) for j in range(m+1)))
    return W,[[comb(i,j)*(W//comb(D,j)) for j in range(m+1)] for i in range(D+1)]

def triangle(p,q,r,degree=0):
    # p(t) q(t*w) r(t*(1-w)) over the full unit square.
    (p,a),(q,b),(r,c)=map(homogeneous,(p,q,r))
    m=len(q)+len(r)-2
    n=len(p)+m-1
    coeff=[[0]*(m+1) for _ in range(n+1)]
    tmp=[[0]*(m+1) for _ in range(m+1)]
    for j,y in enumerate(q):
        for k,z in enumerate(r):
            for h in range(k+1):
                tmp[j+k][j+h]+=y*z*(-1)**h*comb(k,h)
    for i,x in enumerate(p):
        for j,row in enumerate(tmp):
            for k,y in enumerate(row):
                coeff[i+j][k]+=x*y
    Wt,U=inverse_weights(max(degree,n),n)
    Ww,V=inverse_weights(max(degree,m),m)
    d=a*b*c*Wt*Ww
    lo,hi=None,None
    for i,u in enumerate(U):
        linear=[sum(u[h]*row[k] for h,row in enumerate(coeff)) for k in range(m+1)]
        for j,v in enumerate(V):
            val=sum(x*y for x,y in zip(v,linear))
            if lo is None or val<lo:lo=val;li=(i,j)
            if hi is None or val>hi:hi=val;hi_idx=(i,j)
    print('degree',len(U)-1,len(V)-1,'extreme indices',li,hi_idx)
    return F(lo,d),F(hi,d)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--degree',type=int,default=0)
    o=p.parse_args()
    trial=Path(__file__).resolve().parents[1]/'data/refined.json'
    d=json.loads(trial.read_text(encoding='ascii'))
    A,B,L,M=[cheb(d[j],d['den']) for j in ['A','B','L','M']]
    if not(A==rev(A) and M==rev(M)):raise ArithmeticError("symmetry")
    e1=triangle(A,B,rev(L),o.degree)
    show('z <= x',e1,24)
    e2=triangle(B,A,M,o.degree)
    show('x <= z',e2,24)
    half=[x/2**j for j,x in enumerate(M)]
    outer=interval(L)
    inner=interval(half)
    show('H outer',outer,24)
    show('H middle',inner,24)
    low=min(e1[0],e2[0])
    high=max(e1[1],e2[1])
    min_h=min(outer[0],inner[0])
    trialmin=A[0]*B[0]*M[0]
    trialmax=A[0]*B[0]*L[0]
    show('trial min bounded by origin with middle panel',(low,trialmin),24)
    show('trial max bounded by x=1, z=0',(trialmax,high),24)
    show('trial max f from 1-H',(1-sum(half),1-min_h),24)
    # In both directions use limits of interiors approaching corners.
    eps=F(4,10**22)
    dg=10**6*eps
    dh=6001*eps
    show('min g*',(low-dg,trialmin+dg),21)
    show('max g*',(trialmax-dg,high+dg),21)
    show('max f*',(1-sum(half)-dh,1-min_h+dh),21)
if __name__=='__main__':main()
