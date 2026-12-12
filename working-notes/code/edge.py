"""Verify the corner formula and enclose the rate, standard library only.

The input is an approximate stationary product with exact reflection and
continuity at the score endpoints. All range and residual tests are integer.
"""
from fractions import Fraction as Rat
from math import factorial,comb
from pathlib import Path
import json
import argparse
from certify import add,scale,product,rev,require,show,decimal,integral

def powers(a):
    # c[0]=1 and c[1]=2t-1. Build the ordinary power coefficients.
    r=[0]
    u,v=[1],[-1,2]
    for x in a:
        r=add(r,scale(u,x))
        u,v=v,add(product([-2,4],v),scale(u,-1))
    return r

def bound_abs(p):
    # t=(1+cos theta)/2. Use the sum of absolute cosine coefficients.
    d=len(p)-1
    b=[0]*(d+1)
    for j,a in enumerate(p):
        w=a<<(2*(d-j))
        c=comb(2*j,j)
        b[0]+=c*w
        for k in range(1,j+1):
            c=c*(j-k+1)//(j+k)
            b[k]+=2*c*w
    return Rat(sum(map(abs,b)),1<<(2*d))

def log_near_one(x,places):
    # Evaluate log x=2 atanh((x-1)/(x+1)) at the exact rational
    # center. Bound the two-sided series tail by a geometric sum.
    t=(x-1)/(x+1)
    require(abs(t)<Rat(1,4),'log argument too far from one')
    p=(places+12)*10//6+2
    z=sum(2*t**j/j for j in range(1,p+1,2))
    err=2*abs(t)**(p+1)/((p+1)*(1-abs(t)))
    return z-err,z+err

def verify(source,places=120,corrected=False):
    raw=json.loads(source.read_text(encoding='ascii'))
    S=raw['den']
    require(type(S) is int and S>0,'denominator')
    lists=[raw[key] for key in 'ABLM']
    d=len(lists[0])-1
    require(d>0 and all(len(a)==d+1 and all(type(z) is int for z in a)
                        for a in lists),'sized integer lists')
    print('degree',d)
    for key,nums,lower,rmax in zip('ABLM',lists,[90,130,48,48],[50,120,70,70]):
        lo=Rat(nums[0]-sum(map(abs,nums[1:])),S)
        slope=Rat(2*sum(k*k*abs(a) for k,a in enumerate(nums)),S)
        print(key,'lower',decimal(lo,12),'slope <=',decimal(slope,12,True))
        require(lo>Rat(lower,100) and slope<Rat(rmax,100),'range or slope')
    A,B,L,M=map(powers,lists)
    require(rev(A)==A and rev(M)==M,'reflection')
    require(L[0]==S and sum(L)==M[0],'vacancy continuity')
    require(sum(A)*B[0]>S*S,'corner product')
    # Every correlation has common denominator S^2 F. Use exact
    # factorial-weighted convolution instead of the quadrature generator.
    fact=[factorial(i) for i in range(2*d+2)]
    F=fact[-1]
    def corr(p,q):
        pw=[a*fact[i] for i,a in enumerate(p)]
        qw=[b*fact[j] for j,b in enumerate(rev(q))]
        w=product(pw,qw)
        return rev([0]+[a*(F//fact[h+1]) for h,a in enumerate(w)])
    both=lambda p:add(p,rev(p))
    U=both(add(rev(corr(B,L)),corr(M,B)))
    V=scale(add(rev(corr(A,rev(M))),corr(rev(L),A)),2)
    W=add([2*F*S*S],rev(corr(B,A)))
    Z=add([2*F*S*S],both(corr(A,B)))
    R,C,D,E=[product(p,q) for p,q in zip((A,B,L,M),(U,V,W,Z))]
    den=2*F*S**3
    eps=Rat(0)
    for name,p in zip(('row','column','left','middle'),(R,C,D,E)):
        v=bound_abs(add(p,[-den]))/den
        eps=max(eps,v)
        print(name,'residual <=',decimal(v,places+23,True))
    require(eps<Rat(1,100),'large residual')
    w=Rat(S*S,sum(A)*B[0])
    a,b=log_near_one(w,places)
    if corrected:
        require(integral(R)==integral(C),'mass check')
        v=(sum(R)+C[0]-den-integral(C))/den
        def derivative(p):
            return [j*p[j] for j in range(1,len(p))]
        def term(p,y,u,weight):
            z=product(product(derivative(p),add(u,[-den])),y)
            return integral(product(weight,z))/den**2
        v-=term(A,U,R,[0,1])
        v-=term(B,V,C,[-1,1])
        v-=term(L,W,D,[-3,2])
        v-=term(M,Z,E,[0,1])
        require(abs(v)<11*eps,'correction size')
        rlo,rhi=w*(1+v)-160*eps**2,w*(1+v)+160*eps**2
        vlo,vhi=a+v-67*eps**2,b+v+7*eps**2
        print('correction rounded down',decimal(v,places+23))
        print('160 times squared residual <=',decimal(160*eps**2,places+23,True))
    else:
        rlo,rhi=w-22*eps,w+22*eps
        vlo,vhi=a-11*eps,b+11*eps
        print('22 times largest residual <=',decimal(22*eps,places+23,True))
    show('rho',(rlo,rhi),places+4)
    show('log rho',(vlo,vhi),places+4)
    for label,lo,hi in [('rho',rlo,rhi),('log rho',vlo,vhi)]:
        u,v=round(lo,places),round(hi,places)
        require(u==v,'use fewer rounded places')
        print(label,'rounded to',places,'places =',decimal(u,places))
    return rlo,rhi,vlo,vhi

def main():
    p=argparse.ArgumentParser()
    p.add_argument('path',nargs='?',type=Path,
                   default=Path(__file__).resolve().parents[1]/'data/edge.json')
    p.add_argument('--places',type=int,default=120)
    p.add_argument('--corrected',action='store_true')
    a=p.parse_args()
    verify(a.path,a.places,a.corrected)

if __name__=='__main__':main()
