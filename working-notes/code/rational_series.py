"""A direct rational series for A322859 from the four unit panels.

No numerical inputs and no external libraries. See Sections 33 and 34.
The disk estimate is proved separately, checked by series_disk.py.
"""
from fractions import Fraction as Q
from functools import cache,cached_property
from math import comb,factorial,gcd
from pathlib import Path
import argparse
from certify import product,require,show,decimal

@cache
def binomial_row(n):
    return [comb(n,i) for i in range(n+1)]
@cache
def fac(k):return factorial(k)

class Poly:
    def __init__(self,a,d=1):
        if isinstance(a,int):a=[a]
        if isinstance(a,Q):
            d*=a.denominator
            a=[a.numerator]
        while len(a)>1 and a[-1]==0:a.pop()
        g=gcd(d,*a)
        self.a=[v//g for v in a] if g>1 else a
        self.d=d//g
    def __neg__(self):return Poly([-x for x in self.a],self.d)
    def __add__(self,o):
        if not isinstance(o,Poly):o=Poly(o)
        c=gcd(self.d,o.d)
        t,u=o.d//c,self.d//c
        p=[v*t for v in self.a]+[0]*max(0,len(o.a)-len(self.a))
        for j,x in enumerate(o.a):p[j]+=u*x
        return Poly(p,self.d*t)
    __radd__=__add__
    def __mul__(self,o):return Poly(product(self.a,o.a),self.d*o.d)
    def __eq__(self,o):return self.a==o.a and self.d==o.d
    def value(self):return [Q(x,self.d) for x in self.a]
    def at0(self):return Q(self.a[0],self.d)
    def at1(self):return Q(sum(self.a),self.d)
    def mass(self):return sum(Q(x,(i+1)*self.d) for i,x in enumerate(self.a))
    def sym(self):
        p=self+self.star
        return Poly(p.a[:],2*p.d)
    @cached_property
    def star(self):
        b=[0]*len(self.a)
        for i,x in enumerate(self.a):
            for j,y in enumerate(binomial_row(i)):b[j]+=x*y
        b[1::2]=[-x for x in b[1::2]]
        t=Poly(b,self.d)
        t.__dict__['star']=self
        return t
    @cached_property
    def weighted(self):return [v*fac(i) for i,v in enumerate(self.a)]

def corr(p,q):
    # The returned polynomial is a function of 1-t.
    a=product(p.weighted,q.star.weighted)
    d=fac(len(a))
    return Poly([0]+[x*(d//fac(i+1)) for i,x in enumerate(a)],d*p.d*q.d)

def layer(a,b,j):
    return -sum(a[i]*b[j-i] for i in range(j+1))

def coefficients(n):
    A=[Poly(1)];B=[Poly(1)];L=[Poly(1)];M=[Poly(1)]
    left=[];mid=[];col=[];row=[]
    corner=[Q(1)];rate=[Q(1)]
    for j in range(1,n+1):
        left.append(sum(corr(B[i],A[j-1-i]) for i in range(j)))
        p=sum(corr(A[i],B[j-1-i]) for i in range(j))
        mid.append(p+p.star)
        L.append(layer(L,left,j-1))
        M.append(layer(M,mid,j-1))
        require(M[j]==M[j].star and L[j].at0()==0 and L[j].at1()==M[j].at0(),'vacancy')
        col.append(sum(corr(A[i],M[j-i])+corr(L[j-i].star,A[i]).star for i in range(j)))
        B.append(layer(B,col,j-1))
        p=sum(corr(B[i],L[j-i])+corr(M[j-i],B[i]).star for i in range(j))
        row.append(p.sym()+B[j].mass())
        A.append(layer(A,row,j-1))
        require(A[j].mass()==0 and A[j]==A[j].star,'row')
        require(max(len(A[j].a),len(B[j].a))<=2*j+1 and
                max(len(L[j].a),len(M[j].a))<=2*j,'degree')
        corner.append(sum(A[k].at1()*B[j-k].at0() for k in range(j+1)))
        rate.append(-sum(corner[k]*rate[j-k] for k in range(1,j+1)))
    return tuple([p.value() for p in a] for a in (A,B,L,M)),rate

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--order',type=int,default=56)
    p.add_argument('--save',type=Path)
    p.add_argument('--compare',type=Path)
    args=p.parse_args()
    data,rate=coefficients(args.order)
    print('Checked reflection, joins, degrees and row means through',args.order)
    print('j   exact coefficient')
    for j,r in enumerate(rate[:13]):print(j,r)
    text=''.join(f'{j} {r.numerator} {r.denominator}\n' for j,r in enumerate(rate))
    if args.save:args.save.write_bytes(text.encode('ascii'))
    if args.compare:
        other=args.compare.read_text(encoding='ascii')
        require(other.startswith(text),'series coefficients differ')
        print('Stored coefficients agree through',args.order)
    print('j   partial sum (floor to 32 places)     tail upper bound')
    s=Q(0)
    for j,r in enumerate(rate):
        s+=r/2**j
        bound=10*Q(2,3)**(j+1)
        if j and (j%8==0 or j==args.order):print(j,decimal(s,32),decimal(bound,22,True))
    show('rho using the disk bound',(s-bound,s+bound),21)

if __name__=='__main__':main()
