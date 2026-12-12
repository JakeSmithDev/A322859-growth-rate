"""Generate trials for the continuum value at any positive integer pair u>=v.
No rate or input trial is hard-coded. Install python-flint to use --fast.
The independent checker rate_check.py needs only the standard library.
"""
from pathlib import Path
from math import comb,factorial
from itertools import zip_longest
import argparse
import json

class Basic:
    """Integer polynomials, with the same interface used here as fmpz_poly."""
    def __init__(self,x=0):
        self.p=[x] if isinstance(x,int) else list(x)
        while self.p and self.p[-1]==0:self.p.pop()
    def coeffs(self):return self.p
    def __add__(self,y):
        if isinstance(y,int):y=Basic(y)
        return Basic([a+b for a,b in zip_longest(self.p,y.p,fillvalue=0)])
    __radd__=__add__
    def __sub__(self,y):return self+(-1)*y
    def __rsub__(self,y):return y+(-1)*self
    def __mul__(self,y):
        if isinstance(y,int):return Basic([v*y for v in self.p])
        r=[0]*(len(self.p)+len(y.p)-1)
        for i,x in enumerate(self.p):
            for j,z in enumerate(y.p):r[i+j]+=x*z
        return Basic(r)
    __rmul__=__mul__

def make_maps(d,fast):
    # Projection of a polynomial of degree <= 4*d+1 onto its first d+1
    # cosine coefficients, with a common denominator 4^(4*d+1).
    m=4*d+1
    mat=[[(comb(2*j,j+i)<<(2*(m-j)+int(i>0))) if j>=i else 0
          for j in range(m+1)] for i in range(d+1)]
    if fast:
        from flint import fmpz_poly as Poly,fmpz_mat
        p=fmpz_mat(mat)
        def proj(a):
            return (p*fmpz_mat(m+1,1,a+[0]*(m+1-len(a)))).entries()
        one_minus=Poly([1,-1])
        rev=lambda t:t(one_minus)
    else:
        Poly=Basic
        def proj(a):return [sum(x*y for x,y in zip(r,a)) for r in mat]
        revmat=[[(-1)**j*comb(i,j) for i in range(m+1)] for j in range(2*d+2)]
        def rev(t):
            if len(t.p)>2*d+2:raise ValueError('reverse degree')
            return Poly([sum(x*y for x,y in zip(r,t.p)) for r in revmat[:len(t.p)]])
    basis=[Poly([1]),Poly([-1,2])]
    while len(basis)<=d:basis.append(2*basis[1]*basis[-1]-basis[-2])
    def power(a):return sum((x*z for x,z in zip(a,basis)),Poly([]))
    facts=[factorial(i) for i in range(2*d+2)]
    F=facts[-1]
    def corr(a,b):
        p=Poly([x*facts[i] for i,x in enumerate(a.coeffs())])
        q=Poly([y*facts[i] for i,y in enumerate(rev(b).coeffs())])
        return rev(Poly([0]+[z*(F//facts[i+1]) for i,z in enumerate((p*q).coeffs())]))
    return power,rev,corr,proj,F,m

def trial(u,v,d,digits,fast=False):
    if not u>=v>=1 or d<2 or digits<5:raise ValueError('dimensions')
    power,rev,corr,proj,F,m=make_maps(d,fast)
    S=10**digits
    def const(n,w):return [[w]+[0]*d for _ in range(n)]
    a=const(v,S)
    b=const(u,(S*(u+1))//u)
    h=const(u+v,(S*u)//(u+1))
    def improve(p,res,den):
        coeff=(p*(2*den-res)).coeffs()
        if len(coeff)>m+1:raise ArithmeticError('projection degree')
        denom=den<<(2*m)
        return [int((x+denom//2)//denom) for x in proj(coeff)]
    for step in range(1,3001):
        old=a+b+h
        A,B,H=([power(x) for x in values] for values in (a,b,h))
        a=[]
        for i,p in enumerate(A):
            row=sum(rev(corr(q,H[v+j-i-1]))+corr(H[v+j-i],q) for j,q in enumerate(B))
            a.append(improve(p,p*row,u*S**3*F))
        A=list(map(power,a))
        b=[]
        for j,q in enumerate(B):
            col=sum(rev(corr(p,rev(H[v+j-i])))+corr(rev(H[v+j-i-1]),p) for i,p in enumerate(A))
            b.append(improve(q,q*col,v*S**3*F))
        # Reciprocal gauge. Rounding does not enter any error proof.
        scale=a[0][0]
        if scale<=0:raise ArithmeticError('factor update failed')
        a=[[(z*S+scale//2)//scale for z in p] for p in a]
        b=[[(z*scale+S//2)//S for z in p] for p in b]
        A,B=list(map(power,a)),list(map(power,b))
        c=[u*v*F*S**2 for _ in H]
        for i,p in enumerate(A):
            for j,q in enumerate(B):
                c[v+j-i]+=corr(p,q)
                c[v+j-i-1]+=rev(corr(q,p))
        h=[improve(r,r*z,u*v*S**3*F) for r,z in zip(H,c)]
        diff=max(abs(w-z) for x,y in zip(old,a+b+h) for w,z in zip(x,y))
        if diff<=30:break
    else:raise ArithmeticError('failed to stabilize')
    # Fix all joins by adding an affine polynomial. The vacancy must
    # also equal one at the two outer score endpoints.
    def continuous(seq,vacancy=False):
        left=[sum(p[::2])-sum(p[1::2]) for p in seq]
        right=list(map(sum,seq))
        L=[S if vacancy else left[0]]+[(x+y)//2 for x,y in zip(right,left[1:])]
        R=L[1:]+[S if vacancy else right[-1]]
        out=[]
        for i,row in enumerate(seq):
            dl,dr=L[i]-left[i],R[i]-right[i]
            t=[2*z for z in row]
            t[0]+=dl+dr
            t[1]+=dr-dl
            out.append(t)
        return out
    print(u,v,'degree',d,'digits',digits,'steps',step,'change',diff,flush=True)
    return dict(u=u,v=v,den=2*S,A=continuous(a),B=continuous(b),H=continuous(h,True))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--degree',type=int,default=24)
    p.add_argument('--digits',type=int,default=30)
    p.add_argument('--fast',action='store_true')
    p.add_argument('--save',type=Path)
    p.add_argument('pairs',nargs='+',help='u,v u,v ... for integers u>=v>=1')
    opts=p.parse_args()
    out=[]
    for pair in opts.pairs:
        u,v=map(int,pair.split(','))
        t=trial(u,v,opts.degree,opts.digits,opts.fast)
        out.append(t)
        if opts.save:opts.save.write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='ascii')
        else:
            from rate_check import check
            check(t)
if __name__=='__main__':main()
