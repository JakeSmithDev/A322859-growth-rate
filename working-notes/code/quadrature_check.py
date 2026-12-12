"""Verify the rational cubature, high-degree error and rounding budget.
The only extra input for the enclosure of gamma is the uniform
resolvent estimate proved in the study and checked by green_check.py.
This summation verifier uses the Python standard library.
"""
import json
import argparse
from fractions import Fraction as F
from itertools import product,combinations
from math import gcd,lcm,prod
from functools import lru_cache
from pathlib import Path
from certify import show,decimal,require,cheb
ROOT=Path(__file__).resolve().parents[1]
SCALE=1<<56
CHOSEN=list(range(1,13))+[14,17,21,27,35,46,60]

@lru_cache(None)
def det(A):
    if not A:return 1
    return sum((-1)**j*a*det(tuple(r[:j]+r[j+1:] for r in A[1:]))
               for j,a in enumerate(A[0]) if a)

def index(A):
    # A^{-1} has denominator |det| / gcd(det and all cofactors).
    d=abs(det(A))
    if not d:return 0
    h=d
    for i in range(len(A)):
        for j in range(len(A)):
            h=gcd(h,det(tuple(r[:j]+r[j+1:] for r in A[:i]+A[i+1:])))
    return d//h

def mulrows(M,k):
    return [tuple(k*x for x in row) for row in M]
def orthants(M):
    return [[x+(0,0) for x in M],[(0,0)+x for x in M]]
def lattice():
    cell=[(1,0),(0,1),(-1,1)]
    outside=[(1,1),(2,-1),(-1,2)]
    basic=mulrows(cell,2)
    B=sum(orthants(basic),[])
    A,Z=orthants(outside)
    C=[x+tuple(s*y for y in v) for x,v,s in product(cell,cell,(-1,1))]
    main=sorted({index(a) for a in combinations(basic+outside,2)}-{0})
    tri=[x+(0,) for x in basic]+[(0,0,2)]
    tri+=[x+(s,) for x,s in product(cell,(-1,1))]
    three=sorted({index(a) for a in combinations(tri,3)}-{0})
    four=sorted({index(v+w) for i in range(4)
                  for v in combinations(C,i) for w in combinations(B,4-i)}-{0})
    alt=sorted({index(v+w+x+y) for i,j,k in product((0,1),repeat=3)
                  for v in combinations(C,i) for w in combinations(A,j) for x in combinations(Z,k)
                  for y in combinations(B,4-i-j-k)}-{0})
    print('denominators for one cell, one cell + score, pairs, tau:',main,three,four,alt)
    require(12%lcm(*(main+three+four))==0 and 8%lcm(*alt)==0,'bad mesh multiplier')

class Poly:
    def __init__(self,v):
        self.c=list(v) if isinstance(v,(tuple,list)) else [v]
        while len(self.c)>1 and self.c[-1]==0:self.c.pop()
    def __add__(self,b):
        if not isinstance(b,Poly):b=Poly(b)
        out=[0]*max(len(self.c),len(b.c))
        for i,x in enumerate(self.c):out[i]+=x
        for i,x in enumerate(b.c):out[i]+=x
        return Poly(out)
    __radd__=__add__
    def __mul__(self,b):
        if not isinstance(b,Poly):return Poly([x*b for x in self.c])
        out=[0]*(len(self.c)+len(b.c)-1)
        for i,x in enumerate(self.c):
            for j,y in enumerate(b.c):out[i+j]+=x*y
        return Poly(out)
    __rmul__=__mul__
    def __truediv__(self,n):return self*F(1,n)

def envelope(g,S,G,U,J,eps):
    # Absolute-value majorants in the order of quadrature_int.c.
    # M() rounds one scaled product. Linear integer arithmetic is exact.
    M=lambda x,y:x*y+eps
    u=2*U
    y=4*G
    a=M(S,S)
    b=M(J,J)
    r1=(2*a+3*b)/4
    r2=a+(4*M(a,S)+9*M(b,J))/3
    r3=M(g,M(g,12*(2*S+1)+32*g+48*S)+24*M(u,u)
           +12*M(S+g,2*u+y)+12*M(u,y)+3*M(y,y))/24
    r4=M(g,M(M(u,u),3*J+u))
    t=M(g,2*(g+S+u)+y)+eps
    t2=M(t,t)
    r5=(5*t2+4*M(t2,S+G+F(1,4))+12*M(t2,U)+9*M(t2,J))/8
    x=J+2*u
    q=4*S+1
    dd=2*S*S+eps
    gg=M(g,g)
    yy=M(y,y)
    yx=M(y,x)
    uw=M(u,u)
    b0=6*uw+3*yx+yy
    b1=6*(uw+yx)+3*yy
    p6=b0*y+b1*q+6*dd*(x+y)+eps
    r6=M(gg,p6)/12
    r7=(2*M(gg,b1+6*M(S,x+y))+M(gg,3*yy+6*(M(q,y)+dd)))/12
    r8=M(gg,2*y+2*S)/2
    return [r1,r2,r3,r4,r5,r6,r7,r8]

def budget():
    data=json.loads((ROOT/'data/degree.json').read_text(encoding='ascii'))
    ps=[Poly(list(map(F,data[k]))) for k in 'gSGUJ']
    for name,z,v in zip('gSGUJ',ps,('2.18','.44','1.97','2.12','1.65')):
        require(sum(z.c)<F(v),name+' bound')
    p=envelope(*ps,F(0))
    tail=sum(sum(x.c[34:]) for x in p)
    print('combined degree tail from 34 <=',decimal(tail,24,True))
    kappa=F(7,10**18)
    eps=F(1,2*SCALE)
    z=list(map(F,('1.30','.45','2','2.2','1.7')))
    def expr(delta,eta):
        return sum(envelope(*[x+delta for x in z],eta))
    true=expr(kappa,F(0))-expr(F(0),F(0))
    site=expr(2*kappa+eps,eps)-expr(F(0),F(0))
    print('integral perturbation <=',decimal(true,22,True))
    print('site errors including tie and rounding <=',decimal(site,22,True))
    return true+tail,site+tail

def weights(ns):
    return [prod(F(i*i,i*i-j*j) for j in ns if j!=i) for i in ns]
def read(path):
    values={}
    for line in path.read_text(encoding='ascii').splitlines():
        if not line or not line[0].isdigit():continue
        k,*v=map(int,line.split())
        require(k not in values and len(v)==8,'input shape')
        values[k]=[F(t,24*SCALE*(2*k)**d) for t,d in zip(v,[1,2,2,3,2,4,3,2])]
    return values

def corrections():
    def data(f):return json.loads((ROOT/'data'/f).read_text(encoding='ascii'))
    a=data('refined.json')
    b=data('parity.json')
    A,B=(cheb(a[k],a['den']) for k in 'AB')
    d=-(A[1]/A[0]+2*B[1]/B[0])/12
    return [d-F(sum((-1)**i*x for i,x in enumerate(b[k]['U'])),8*b['den'])
            for k in ('even','odd')]

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--partial',action='store_true')
    o=parser.parse_args()
    lattice()
    integral,sites=budget()
    A=read(ROOT/'data/quadrature-lp.txt')
    B=read(ROOT/'data/quadrature-t.txt')
    steps=[k for k in CHOSEN if k*12 in A and k*8 in B]
    if not o.partial:require(steps==CHOSEN,'incomplete run')
    print('steps:',steps)
    def estimate(ns):
        w=weights(ns)
        return [sum(d*(x+y) for k,d in zip(ns,w) for x,y in [(A[12*k][j],B[8*k][j])])
                for j in range(8)]
    for j in [4,8,12,16,18,19]:
        if j<=len(steps):
            print('degree count',j,'estimate',decimal(sum(estimate(steps[:j])),18))
    if o.partial:return
    w=weights(steps)
    for j in range(19):
        require(sum(v/F(k**(2*j)) for k,v in zip(steps,w))==int(j==0),'weight')
    l=sum(map(abs,w))
    print('sum absolute weights <=',decimal(l,12,True))
    vals=estimate(steps)
    print('individual terms rounded down')
    print(' '.join(decimal(v,16) for v in vals))
    em=integral+l*sites
    print('absolute error <=',decimal(em,19,True))
    v=sum(vals)
    show('gamma',(v-em,v+em),14)
    for key,a in zip(('c_even','c_odd'),corrections()):
        err=em+F(1,10**12)
        show(key,(a+v-err,a+v+err),14)
if __name__=='__main__':main()
