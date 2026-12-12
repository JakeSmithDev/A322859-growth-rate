"""Rational checks for one- and two-copy parity averages. Standard library only."""
import argparse
import json
from pathlib import Path
from fractions import Fraction as F
from math import factorial
from certify import require,decimal,show,rev,add,scale,product,integral
from edge import powers,bound_abs

def log_range(w,n):
    t=(1-w)/(1+w)
    require(0<t<F(1,4),'log argument')
    T=10**(n+24)
    K=(T.bit_length()+3)//4
    a,b=t.numerator,t.denominator
    v=T*a//b
    z=0
    for j in range(K):
        z+=2*v//(2*j+1)
        v=v*a*a//(b*b)
    return F(-z-6*K-1,T),F(-z,T)

def derivative(v):
    return [i*v[i] for i in range(1,len(v))]

def mul(*xs):
    u=[1]
    for v in xs:u=product(u,v)
    return u

def verify(path,t,n,max_eps=F(1,1000)):
    doc=json.loads(path.read_text(encoding='ascii'))
    require(t==doc['power'] and t in (1,2),'wrong power')
    S=doc['den']
    v=[doc[z] for z in 'ABLM']
    d=len(v[0])-1
    require(d>0 and type(S) is int and S>0,'bad input')
    print('power',t,'degree',d,'scale bits',S.bit_length())
    for name,c,low,high in zip('ABLM',v,[1,F(1,3),F(2,5),F(2,5)],[2,F(2,3),F(11,10),F(11,10)]):
        require(len(c)==d+1 and all(type(q) is int for q in c),'coefficients')
        delta=sum(map(abs,c[1:]))
        l,h=F(c[0]-delta,S),F(c[0]+delta,S)
        slope=F(2*sum(j*j*abs(z) for j,z in enumerate(c)),S)
        require(low<l<h<high and slope<1,'range')
        print(name,'lower',decimal(l,12),'upper',decimal(h,12,True),'slope <=',decimal(slope,12,True))
    A,B,L,M=map(powers,v)
    require(A==rev(A) and M==rev(M),'reflection')
    require(L[0]==S and sum(L)==M[0],'score joins')
    fact=[factorial(j) for j in range(2*d+2)]
    D=fact[-1]*S*S
    N=S*D
    T=S*D**t
    def corr(p,q):
        m=product([a*fact[j] for j,a in enumerate(p)],
                  [b*fact[j] for j,b in enumerate(rev(q))])
        return rev([0]+[a*(fact[-1]//fact[j+1]) for j,a in enumerate(m)])
    both=lambda p:add(p,rev(p))
    Y=both(add(rev(corr(B,L)),corr(M,B)))
    C=add(rev(corr(A,rev(M))),corr(rev(L),A))
    Z=add([D],rev(corr(B,A)))
    W=add([D],both(corr(A,B)))
    mult=[1] if t==1 else C
    R=product(A,Y)
    r=product(B,C)
    e=add(R,[-N])
    f=add(product(B,add([D**t],product(mult,C))),scale(mult,-S*D))
    u=add(product(L,Z),[-N])
    v=add(product(M,W),[-N])
    require(integral(R)==2*integral(r)==2*integral(u)+integral(v)
            -D*(2*integral(L)+integral(M))+3*N,'integrated mass')
    require(C[0]==integral(product(A,L))*fact[-1],'corner integral')
    eps=F(0)
    for name,num,den in [('row',e,N),('column',f,T),('outer',u,N),('middle',v,N)]:
        y=bound_abs(num)/den
        eps=max(eps,y)
        print(name,'residual <=',decimal(y,n+15,True))
    require(eps<min(F(1,1000),max_eps),'insufficient accuracy')
    delta=(sum(e)-integral(e))/N
    for p,y,Q,weight in [(A,Y,e,[0,1]),(L,Z,u,[-3,2]),(M,W,v,[0,1])]:
        delta-=integral(mul(weight,derivative(p),y,Q))/N**2
    delta+=integral(mul([-2,2],derivative(C),f,add([N],scale(r,-1))))/(D*T*N)
    require(abs(delta)<14*eps,'large correction')
    w=(1+F(C[0],D)**t)**2/(4*F(sum(A),S)**t)
    require(0<w<1,'bad corner')
    a,b=log_range(w,n)
    l,h=a+t*delta-312*t*eps**2,b+t*delta+312*t*eps**2
    y=w*(1+t*delta)
    a,b=y-1100*eps**2,y+1100*eps**2
    print('correction floor',decimal(delta,n+15))
    print('1100 times residual squared <=',decimal(1100*eps**2,n+15,True))
    for name,x,z in [('rate',a,b),('log rate',l,h)]:
        require(round(x,n)==round(z,n),'rounded digits differ')
        show(name,(x,z),n+6)
        print(name,'rounded',decimal(round(x,n),n))
    return a,b,l,h

def compare(path,n):
    a,b,l,h=verify(path/'group1.json',1,n)
    c,d,g,j=verify(path/'group2.json',2,n)
    row,=[row for row in (path/'edge-check.txt').read_text(encoding='ascii').splitlines()
          if row.startswith('rho [')]
    r,s=map(F,row[5:-1].split(', '))
    require(0<r<s<a<b and b*b<c<d<1,'strict comparisons')
    print('Consequences per k, n=2k')
    for name,p,q in [('conditional odd after even',r*r/b,s*s/a),
                     ('both vs independent',r*r/(b*b),s*s/(a*a)),
                     ('second moment vs square',c/(b*b),d/(a*a)),
                     ('second moment vs both',c/(s*s),d/(r*r))]:
        show(name,(p,q),32)
    print('Both strict gaps verified using the Section 6.6 interval.')
    print('Observed roots per k from integer sums')
    # Only use integer powers and bisection here.
    def root(P,Q,k):
        v=10**15
        lo,hi=0,2*v
        require(P>0 and P*v**k<Q*hi**k,'root bracket')
        while hi-lo>1:
            mid=(lo+hi)//2
            if Q*mid**k<=P*v**k:lo=mid
            else:hi=mid
        return decimal(F(lo,v),15)
    for line in (path/'block-stats.txt').read_text(encoding='ascii').splitlines():
        if not line.startswith('k '):continue
        k,m,x,y,z=map(int,line.split()[1::2])
        u=factorial(k)
        require(0<x<z and y*y>x*m and z*m>y*y,'finite comparisons')
        print(k,root(y,m*u,k),root(z,m*u*u,k),root(x*m,y*y,k),root(z*m,y*y,k))
    def pair(file,label):
        rows=(path/file).read_text(encoding='ascii').splitlines()
        row,=[z for z in rows if z.startswith(label+' [')]
        return [F(x) for x in row.split('[')[1].split(']')[0].split(', ')]
    x,y=pair('fredholm-deep.txt','C')
    p,q=pair('group-constant.txt','one-parity constant')
    require(1<p<q<x<y,'constant ordering')
    show('conditional multiplier',(x/q,y/p),18)
    show('dependence multiplier',(x/(q*q),y/(p*p)),18)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',type=Path,default=Path('data'))
    p.add_argument('--places',type=int,default=72)
    o=p.parse_args()
    compare(o.data,o.places)
