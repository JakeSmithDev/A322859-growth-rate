"""Exact integer verifier for large corner certificates. Uses python-flint.
No trial generation or numerical linear solver enters this program.
"""
import argparse
import json
from math import factorial
from fractions import Fraction as F
from pathlib import Path
import sys
from flint import fmpz, fmpz_poly as Poly
from certify import decimal,require,show

X=Poly([0,1])

def power(c):
    # Direct three-term recurrence. No projection or coefficient rounding.
    p=Poly([c[0]])
    u,v=Poly([1]),2*X-1
    for t in c[1:]:
        if t:p+=v*fmpz(t)
        u,v=v,(4*X-2)*v-u
    return p

def reflect(p):
    return p(1-X)

def cheb_bound(p):
    # Coefficients of (4z)^m p((1+z)^2/(4z)) with m=deg(p).
    if not p:return F(0)
    A=Poly([1,2,1])
    cache={}
    def go(a):
        m=len(a)-1
        if m==0:return Poly(a)
        k=(m+1)//2
        if k not in cache:cache[k]=A**k
        left=go(a[:k]).left_shift(m+1-k)*(fmpz(1)<<(2*(m+1-k)))
        return left+cache[k]*go(a[k:])
    r=go(p.coeffs()).coeffs()
    m=p.degree()
    require(len(r)==2*m+1 and r==r[::-1],'Laurent symmetry')
    require(sum(r)==(p(1)<<(2*m)),'evaluation at one')
    return F(int(sum(map(abs,r))),1<<(2*m))

def log_bound(w,places):
    z=(1-w)/(1+w)
    require(0<z<F(1,8),'log range')
    a,b=z.numerator,z.denominator
    base=10**(places+24)
    K=(base.bit_length()+5)//6
    v=(base*a)//b
    num=0
    for j in range(K):
        num+=2*v//(2*j+1)
        v=(v*a*a)//(b*b)
    return F(-num-6*K-1,base),F(-num,base)

def integral(p):
    """Exact sum p_i/(i+1), with binary splitting for the remainders."""
    def add(i,j):
        if i+1==j:return small[i],i+1
        k=(i+j)//2
        a,b=add(i,k)
        c,d=add(k,j)
        return a*d+c*b,b*d
    total=fmpz(0)
    small=[]
    for j in range(p.degree()+1):
        v,r=divmod(p[j],j+1)
        total+=v
        small.append(int(r))
    if not small:return F(0)
    return int(total)+F(*add(0,len(small)))

def verify(file,places,corrected=False):
    raw=json.loads(file.read_text(encoding='ascii'))
    S=raw['den']
    require(type(S) is int and S>0,'denominator')
    c=[raw[key] for key in 'ABLM']
    d=len(c[0])-1
    require(d>0 and all(len(v)==d+1 and all(type(q) is int for q in v)
                        for v in c),'integer coefficients')
    print('degree',d,'scale bits',S.bit_length(),flush=True)
    for name,v,a,b in zip('ABLM',c,[90,130,48,48],[50,120,70,70]):
        low=F(v[0]-sum(map(abs,v[1:])),S)
        high=F(2*sum(i*i*abs(q) for i,q in enumerate(v)),S)
        require(low>F(a,100) and high<F(b,100),'range or slope')
        print(name,'lower',decimal(low,12),'slope <=',decimal(high,12,True))
    A,B,L,M=map(power,c)
    require(A==reflect(A) and M==reflect(M),'reflection')
    require(L(0)==S and L(1)==M(0),'vacancy continuity')
    require(A(1)*B(0)>S*S,'corner product')
    print('derivative, corner and join tests passed',flush=True)
    fact=[fmpz(1)]
    for j in range(1,2*d+2):fact.append(fact[-1]*j)
    common=fact[-1]
    require(common==factorial(2*d+1),'factorial')
    reverse=[fmpz(1)]*len(fact)
    for j in range(len(fact)-1,0,-1):reverse[j-1]=reverse[j]*j
    def corr(p,q):
        a=Poly([v*fact[i] for i,v in enumerate(p.coeffs())])
        b=Poly([v*fact[i] for i,v in enumerate(reflect(q).coeffs())])
        t=[v*reverse[i+1] for i,v in enumerate((a*b).coeffs())]
        return reflect(Poly([0]+t))
    den=2*common*fmpz(S)**3
    scale=2*common*fmpz(S)**2
    both=lambda p:p+reflect(p)
    expressions=[
       ('row',A,X,lambda:both(reflect(corr(B,L))+corr(M,B))),
       ('column',B,X-1,lambda:2*(reflect(corr(A,reflect(M)))+corr(reflect(L),A))),
       ('left',L,2*X-3,lambda:scale+reflect(corr(B,A))),
       ('middle',M,X,lambda:scale+both(corr(A,B)))]
    eps=F(0)
    correction=F(0)
    for name,p,weight,get in expressions:
        y=get()
        q=p*y-den
        require(q.degree()<=3*d+1,'residual degree')
        v=cheb_bound(q)/int(den)
        eps=max(eps,v)
        print(name,'residual <=',decimal(v,places+23,True),flush=True)
        if corrected:
            if name=='row':
                mass=integral(q)
                correction+=int(q(1))-mass
            elif name=='column':
                require(mass==integral(q),'two mass values')
                correction+=int(q(0))
            h=weight*p.derivative()*y*q
            require(h.degree()<=6*d+2,'correction degree')
            correction-=integral(h)/int(den)
            del h
        del q,y
    require(eps<F(1,100),'large residual')
    w=F(S*S,int(A(1)*B(0)))
    l,h=log_bound(w,places)
    if corrected:
        correction/=int(den)
        require(abs(correction)<11*eps,'correction size')
        r=w*(1+correction)
        rlo,rhi=r-160*eps**2,r+160*eps**2
        vlo,vhi=l+correction-67*eps**2,h+correction+7*eps**2
        print('correction rounded down',decimal(correction,places+23))
        print('160 times squared residual <=',decimal(160*eps**2,places+23,True))
    else:
        rlo,rhi=w-22*eps,w+22*eps
        vlo,vhi=l-11*eps,h+11*eps
        print('22 times largest residual <=',decimal(22*eps,places+23,True))
    show('rho',(rlo,rhi),places+8)
    show('log rho',(vlo,vhi),places+8)
    for label,lo,hi in [('rho',rlo,rhi),('log rho',vlo,vhi)]:
        require(round(lo,places)==round(hi,places),'request fewer places')
        print(label,'rounded to',places,'places =',decimal(round(lo,places),places))
    return rlo,rhi,vlo,vhi

def main():
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    p=argparse.ArgumentParser()
    p.add_argument('trial',type=Path)
    p.add_argument('--places',type=int,required=True)
    p.add_argument('--cross',action='store_true')
    p.add_argument('--corrected',action='store_true')
    o=p.parse_args()
    trial=verify(o.trial,o.places,o.corrected)
    if o.cross:
        from edge import verify as original
        a,b,c,d=original(o.trial,o.places,o.corrected)
        require((a,b)==trial[:2],'independent rational endpoints do not match')
        require(max(c,trial[2])<min(d,trial[3]),'log intervals disjoint')
        print('Exact rho endpoints match standard-library checker. Both log intervals overlap.')

if __name__=='__main__':main()
