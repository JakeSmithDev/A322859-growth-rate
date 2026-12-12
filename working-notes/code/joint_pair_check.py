"""Exact polynomial certificate for obstruction in a full A322859 permutation.

Pure standard library. No trial generator, matrix solver or discretized
quadrature is needed to check the bounds.
"""
from argparse import ArgumentParser
from pathlib import Path
from math import factorial
from fractions import Fraction as Q
import json
from certify import (add,scale,product,integral,rev,require,decimal,show,
                     exponential)
from edge import powers,bound_abs,log_near_one
from group_check import derivative

def rho_range(tag):
    rows=Path('data/edge-check.txt').read_text(encoding='ascii').splitlines()
    s=next(t for t in rows if t.startswith(tag+' ['))
    return tuple(map(Q,s.split('[')[1][:-1].split(', ')))

def total(*a):
    v=[0]
    for u in a:v=add(v,u)
    return v

def verify(path,n):
    obj=json.loads(path.read_text(encoding='ascii'))
    S=obj['den']
    names='ABFDLMH'
    c=[obj[key] for key in names]
    d=len(c[0])-1
    require(type(S) is int and S>0 and d>=1,'degree or scale')
    print('degree',d,'scale bits',S.bit_length())
    for key,p in zip(names,c):
        require(len(p)==d+1 and all(type(x) is int for x in p),'polynomial '+key)
        t=sum(map(abs,p[1:]))
        lo,hi=Q(p[0]-t,S),Q(p[0]+t,S)
        slope=Q(2*sum(i*i*abs(x) for i,x in enumerate(p)),S)
        print(key,'lower',decimal(lo,15),'upper',decimal(hi,15,True),
              'slope <=',decimal(slope,15,True))
        require(Q(1,4)<lo<=hi<2 and slope<4,'range '+key)
    polys=list(map(powers,c))
    A,B,F,D,L,M,H=polys
    require(sum(B)==F[0] and sum(L)==M[0] and sum(M)==H[0],'continuous pieces')
    require(L[0]==sum(H)==S,'vacancy endpoints')
    corner=Q(sum(A)*sum(D)*sum(F)**2,S**4)
    require(2<corner<3,'corner')
    print('corner floor',decimal(corner,n+6))
    fact=[factorial(i) for i in range(4*d+3)]
    K=fact[-1]
    def conv(p,q):
        v=product([w*fact[i] for i,w in enumerate(p)],
                  [w*fact[i] for i,w in enumerate(q)])
        return [0]+[w*(K//fact[j+1]) for j,w in enumerate(v)]
    def cross(p,q):
        return rev(conv(p,rev(q)))
    # C and R have denominator N. E and G have denominator NS.
    N=K*S*S
    C0=add(conv(D,M),cross(rev(D),L))
    C1=add(conv(D,H),cross(rev(D),M))
    R0=conv(A,B)
    R1=add(conv(A,F),cross(rev(A),B))
    require(sum(C0)==C1[0] and sum(R0)==R1[0] and R0[0]==0,'first joins')
    E0,E1=product(B,R0),product(F,R1)
    G0,G1=product(B,C0),product(F,C1)
    # Every Y has denominator N squared.
    Y=[total(cross(B,G0),cross(F,G1),conv(rev(B),G1)),
       total(cross(A,G0),conv(rev(A),G1),product(C0,R0)),
       add(cross(A,G1),product(C1,R1)),
       total(conv(E0,rev(L)),cross(M,E0),conv(E1,rev(M)),cross(H,E1)),
       add([N*N],conv(rev(D),E0)),
       total([N*N],cross(D,E0),conv(rev(D),E1)),
       add([N*N],cross(D,E1))]
    den=N*N*S
    P=[product(y,p) for y,p in zip(Y,polys)]
    require(sum(Y[1])==Y[2][0] and sum(Y[4])==Y[5][0]
            and sum(Y[5])==Y[6][0],'second joins')
    require(Y[4][0]==sum(Y[6])==N*N and sum(Y[2])==sum(C1)*sum(R1),
            'marginal endpoints')
    eps=Q(0)
    errors=[add(p,[-den]) for p in P]
    for key,e in zip(names,errors):
        a=bound_abs(e)/den
        print(key,'residual <=',decimal(a,n+20,True))
        eps=max(a,eps)
    require(0<eps<Q(1,10**20),'trial accuracy')
    mass=integral(P[0])/den
    vacant=(integral(L)+integral(M)+integral(H))/S
    require(integral(P[3])==mass*den==(integral(P[1])+integral(P[2]))/2
            ==integral(product(E0,C0))+integral(product(E1,C1))
            ==sum(map(integral,P[4:]))-vacant*den,'mass equality')
    bdy=Q(sum(P[0])+sum(P[3])+2*sum(P[2]),den)
    X=[product([z,1],product(derivative(p),y))
       for z,p,y in zip([0,0,1,0,-1,0,1],polys,Y)]
    require(bdy==3*mass+sum(map(integral,X))/den-3+vacant,'radial identity')
    delta=bdy-4-2*(mass-1)-sum(integral(product(x,e))
                               for x,e in zip(X,errors))/den**2
    require(abs(delta)<128*eps,'correction size')
    err=3*10**16*eps**2
    print('correction floor',decimal(delta,n+20))
    print('error <=',decimal(err,n*2+6,True))
    a,b=rho_range('rho')
    u,v=rho_range('log rho')
    require(0<a<b<1 and -1<u<v<0,'A322859 enclosure')
    ea,eb=exponential(-Q(1,2),120)
    la,lb=[sum(vv) for vv in zip(log_near_one(Q(3,2),n+12),
                                 log_near_one(Q(4,3),n+12))]
    ca,cb=log_near_one(corner/2,n+12)
    low,high=(1+delta-err)/corner,(1+delta+err)/corner
    out=[
      ('log count per k less twice log k',(-2-lb-cb+delta-err,-2-la-ca+delta+err)),
      ('count root divided by k squared',(low*ea**4,high*eb**4)),
      ('log probability per k',(-3*lb-cb-2*v+delta-err,-3*la-ca-2*u+delta+err)),
      ('probability root',(low/(4*b*b),high/(4*a*a)))]
    for tag,(q,r) in out:
        require(q<r and round(q,n)==round(r,n),'rounding '+tag)
        show(tag,(q,r),n+6)
        print(tag,'rounded',decimal(round(q,n),n))
    print('All full permutation obstruction checks passed.')

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--file',type=Path,default=Path('data/joint-pair.json'))
    p.add_argument('--places',type=int,default=64)
    o=p.parse_args()
    verify(o.file,o.places)
if __name__=='__main__':main()
