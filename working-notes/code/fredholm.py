"""Certified evaluation of the common constant for A322859.

All certificate checks are integer or rational arithmetic. python-flint
accelerates integer matrix products and determinants. Floating point is
used only for elapsed times. See the companion note for the error proof.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb,lcm,isqrt
import argparse
import json
from pathlib import Path
from time import perf_counter
from flint import fmpz_mat
from certify import (require,cheb,rev,product,integral,corr,
                     average_with_reverse,decimal,exponential,show)

# A polynomial in two variables is a dictionary {(i,j): coefficient}.
def plus(P,Q,m=1):
    R=P.copy()
    for k,v in Q.items():R[k]=R.get(k,0)+m*v
    return {k:v for k,v in R.items() if v}

def times(P,Q):
    R={}
    for (i,j),v in P.items():
        for (a,b),w in Q.items():
            h=(i+a,j+b)
            R[h]=R.get(h,0)+v*w
    return {k:v for k,v in R.items() if v}

def scale(P,m):
    return {k:v*m for k,v in P.items() if v*m}

# Affine forms are triples (constant, first-variable coefficient,
# second-variable coefficient). They store twice the physical coordinate.
def affine(a,b,m=1):
    return tuple(x+m*y for x,y in zip(a,b))

def reflect(a,k):
    return (k-a[0],-a[1],-a[2])

def sample(a,above):
    return 4*a[0]+a[1]*(1 if above else 3)+a[2]*(3 if above else 1)

def coordinate(i,first,mirror):
    s,p=i
    f=(2*p,int(first),int(not first))
    return reflect(f,4 if s=='C' else 2) if mirror else f

def polynomial(coeff,form):
    a,b,c=form
    R={}
    for k,v in enumerate(coeff):
        if not v:continue
        for i in range(k+1 if b else 1):
            for j in range(k-i+1 if c else 1):
                t=v*comb(k,i)*comb(k-i,j)*a**(k-i-j)*b**i*c**j
                if t:R[i,j]=R.get((i,j),0)+t
    return {k:v for k,v in R.items() if v}

class Trial:
    def __init__(self,path):
        data=json.loads(path.read_text(encoding='ascii'))
        self.base=data['den']
        self.norm=8*self.base**3
        self.q={n:cheb(data[n],self.base) for n in 'ABLM'}
        self.m=2*max(len(x)-1 for x in self.q.values())
        self.coeff={}
        for n,p in self.q.items():
            vals=[a*self.base/(2**i) for i,a in enumerate(p)]
            require(all(x.denominator==1 for x in vals),'nonintegral affine substitution')
            self.coeff[n]=[int(x) for x in vals]
        require(self.q['A']==rev(self.q['A']) and self.q['M']==rev(self.q['M']),'symmetry')
    @lru_cache(None)
    def at(self,name,form):
        return polynomial(self.coeff[name],form)
    def g(self,x,z,s,above):
        # z is 2*y. The affine form for it stores 2*z.
        if not (0<sample(x,above)<8 and 0<sample(z,above)<16):
            return {}
        if sample(z,above)>8:z=reflect(z,4)
        a=self.at('A',x)
        b=self.at('B',z)
        h=(self.at('L',affine(s,(2,0,0))) if sample(s,above)<0 else
           self.at('L',reflect(s,4)) if sample(s,above)>8 else self.at('M',s))
        return times(times(a,b),h)
    def entry(self,i,j,mirror,above,odd):
        left,right=i[0],j[0]
        a,b=coordinate(i,True,False),coordinate(j,False,mirror)
        const={(0,0):self.base**3}
        if left==right:
            return {} if odd or left=='S' else const
        forms={left:a,right:b}
        if 'S' not in forms:
            x,z=forms['R'],forms['C']
            return plus(scale(self.g(x,z,affine(z,x,-1),above),2),const,-1)
        s=forms['S']
        if 'R' in forms:
            x=forms['R']
            return self.g(x,affine(s,x),s,above)
        z=forms['C']
        return scale(self.g(affine(z,s,-1),z,s,above),2)
    def kernel(self,odd,sign):
        types=[('R',0)]+([] if odd else [('C',0),('C',1)])+[('S',j) for j in (-1,0,1)]
        mats=[]
        for above in (True,False):
            D={}
            for i,a in enumerate(types):
                for j,b in enumerate(types):
                    v=plus(self.entry(a,b,False,above,odd),
                           self.entry(a,b,True,above,odd),sign)
                    D[i,j]=scale(v,1 if b[0]=='C' else 2)
                    require(all(p<=self.m and q<=self.m for p,q in v),'kernel degree')
            mats.append(D)
        U,L=mats
        V={k:plus(L[k],U[k],-1) for k in U}
        return len(types),U,V
    def square(self):
        a,b,l,m=[product(self.q[n],self.q[n]) for n in 'ABLM']
        return (integral(product(l,rev(corr(b,a))))+
                integral(product(m,average_with_reverse(corr(a,b)))))

def lags(V,d):
    entries=[[] for _ in range(d)]
    for (i,j),p in V.items():
        for (a,b),v in p.items():
            entries[i].append((j,a+b+1,a,v))
    return entries

def transfer(entries,d,den,degree,total):
    # Rows of the Volterra integration matrix multiplied by lcm(1..total)*den.
    # Output degree r = a+b+1+input degree. The divisor r-a is always positive.
    L=lcm(*range(1,total+1))
    div=[0]+[L//i for i in range(1,total+1)]
    A=[]
    for r in range(total+1):
        for row in entries:
            out=[0]*((degree+1)*d)
            for j,lag,a,c in row:
                if 0<=r-lag<=degree:
                    out[(r-lag)*d+j]+=c*div[r-a]
            A.append(out)
    return A,L*den

def forward(A,d,N,T,degree,S):
    # Fixed-point coefficient solve with divide-and-conquer integer products.
    def solve(lo,hi,rhs):
        if hi-lo==1:
            return [[(int(z)+T//2)//T for z in r] for r in rhs]
        mid=(hi+lo)//2
        cut=(mid-lo)*d
        left=solve(lo,mid,rhs[:cut])
        sub=fmpz_mat([r[lo*d:mid*d] for r in A[mid*d:hi*d]])
        next_rhs=fmpz_mat(rhs[cut:])-sub*fmpz_mat(left)
        right=solve(mid,hi,next_rhs.tolist())
        return left+right
    rhs=[[0]*N for _ in range((degree+1)*d)]
    for i in range(N):rhs[i][i]=T*S
    return solve(0,degree+1,rhs)

def component(trial,odd,sign,degree,prec,probe=False,deep=False):
    start=perf_counter()
    d,W,V=trial.kernel(odd,sign)
    m=trial.m
    N=(m+1)*d
    D=trial.norm
    require(degree>=m,'solution degree too low')
    top=degree+max((a+b+1 for p in V.values() for a,b in p),default=0)
    Tmat,T=transfer(lags(V,d),d,D,degree,top)
    S=10**prec
    Y=forward(Tmat,d,N,T,degree,S)
    # Verify the full residual of the proposed polynomial, including its tail.
    matY=fmpz_mat(Y)
    err=(fmpz_mat(Tmat)*matY).tolist()
    for i,row in enumerate(Y):
        for j,c in enumerate(row):
            err[i][j]+=T*(c-(S if i==j else 0))
    r=sum(abs(int(x)) for row in err for x in row)
    w=sum(abs(x) for p in W.values() for x in p.values())
    eps=F(r,T*S)
    bound=F(w,D)
    print('parity',int(odd),'reflection',sign,'d',d,'rank',N,'deg',degree,
          'maxdeg',top,'W <=',int(bound)+1,'resid*W <=',decimal(eps*bound,30 if deep else 22,True),
          'seconds %.3f'%(perf_counter()-start),flush=True)
    if probe:return
    require(eps*bound<F(1,10**(23 if deep else 17)),'increase solution degree')
    # Moment matrix M sends polynomial coefficients of Y to integral W Y.
    L=lcm(*range(1,degree+m+2))
    div=[0]+[L//i for i in range(1,degree+m+2)]
    M=[[0]*((degree+1)*d) for _ in range(N)]
    for (i,j),p in W.items():
        for (a,b),x in p.items():
            row=M[a*d+i]
            for k in range(degree+1):
                row[k*d+j]+=x*div[k+b+1]
    P=fmpz_mat(M)*matY
    scale=D*L*S
    for i in range(N):
        P[i,i]+=scale
    det=F(int(P.det()),scale**N)
    require(det>0,'nonpositive determinant')
    print('det >=',decimal(det,22),'elapsed seconds %.3f'%(perf_counter()-start),flush=True)
    return det

def sqrt_interval(below,above,places):
    q=10**places
    a=below*q*q
    b=above*q*q
    return F(isqrt(a.numerator//a.denominator),q),F(isqrt(b.numerator//b.denominator)+1,q)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--deep',action='store_true')
    p.add_argument('--degree',type=int)
    p.add_argument('--precision',type=int,default=80)
    p.add_argument('--probe',action='store_true')
    o=p.parse_args()
    # The bounds use the corresponding separate certificate from certify.py.
    filename='refined.json' if o.deep else 'witness.json'
    o.error=F(3,10**19) if o.deep else F(4,10**11)
    o.degree=o.degree or (130 if o.deep else 92)
    t=Trial(Path(__file__).resolve().parents[1]/'data'/filename)
    m=t.square()
    require(F(1)<m<F(102,100),'bad integral')
    show('integral G^2',(m,m),25)
    dl=dh=F(1)
    for odd in (False,True):
        for sign in (1,-1):
            det=component(t,odd,sign,o.degree,o.precision,o.probe,o.deep)
            if not o.probe:
                dl*=F(decimal(det,44))
                dh*=F(decimal(det,44,True))
    if o.probe:return
    show('product of small determinants',(dl,dh),27)
    dl,dh=sqrt_interval(2/dh,2/dl,41)
    show('constant before trial error',(dl*exponential(-m/2)[0],dh*exponential(-m/2)[1]),27)
    print('log error bound from companion note:',o.error)
    rl,rh=dl*exponential(-m/2-o.error)[0],dh*exponential(-m/2+o.error)[1]
    show('C',(rl,rh),24)
    print('All determinant checks passed.')

if __name__=='__main__':
    main()
