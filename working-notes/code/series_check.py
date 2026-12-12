"""Verify a rational corner enclosure using pieces of unequal lengths.

This uses Python integers and fractions and no knowledge of the algorithm
that produced the trial. The three cross sections are integrated exactly.
"""
from fractions import Fraction as Q
from bisect import bisect_right
from math import comb,factorial,gcd,lcm
from pathlib import Path
import json
import argparse
from certify import product,add,require,show,decimal
from edge import bound_abs

def shift(p,t):
    if not t:return p
    out=[0]*len(p)
    for j,x in enumerate(p):
        if not x:continue
        w=x
        for l in reversed(range(j+1)):
            out[l]+=comb(j,l)*w
            w*=t
    return out

def difference(p,q):
    return add(p,[-v for v in q])

def cosine(num):
    d=len(num)-1
    vals=[0]*(d+1)
    for j,x in enumerate(num):
        q=x<<(2*(d-j))
        for k in range(j+1):vals[k]+=(int(k!=0)+1)*q*comb(2*j,j+k)
    return vals,1<<(2*d)

class Curve:
    # Raw common denominator, local numerator in powers of x-a.
    def __init__(self,pp,hi,den):
        self.pp=pp
        self.knots=sorted(pp)
        self.lo=self.knots[0]
        self.hi=hi
        self.den=den
        require(self.knots[-1]<self.hi and self.den>0,'support')
    def at(self,a):
        require(self.lo<=a<self.hi,'evaluation')
        key=self.knots[bisect_right(self.knots,a)-1]
        return shift(self.pp[key],a-key)
    def last(self):
        a=self.knots[-1]
        return Q(shift(self.pp[a],self.hi-a)[0],self.den)
    def first(self):
        return Q(self.pp[self.lo][0],self.den)
    def intervals(self):
        return zip(self.knots,self.knots[1:]+[self.hi])
    def jumps(self,flip):
        prev=[0]
        out={}
        for a,b in self.intervals():
            d=difference(self.pp[a],prev)
            if a>self.lo:require(d[0]==0,'discontinuity')
            if any(d):out[a]=d
            prev=shift(self.pp[a],b-a)
        out[self.hi]=[-x for x in prev]
        for a,p in out.items():
            for j in range(len(p)):p[j]*=factorial(j)*(-1 if flip and j%2==0 else 1)
        return {-a:p for a,p in out.items()} if flip else out
    def bounds(self,stretch,order):
        low=None
        high=Q(0)
        for a,b in self.intervals():
            p=[x*(b-a)**i for i,x in enumerate(self.pp[a])]
            vals,d=cosine(p)
            m=vals[0]-sum(map(abs,vals[1:]))
            s=2*sum(k*k*abs(x) for k,x in enumerate(vals))
            if m*order>=d*self.den:lo=Q(m,d*self.den)
            else:
                # A finer positivity test. Used only if the constant
                # term does not dominate all nonconstant modes.
                k=max(len(p),2*order+1)**4
                best=None
                w=[x*k**i for i,x in enumerate(reversed(p))]
                for j in range(k+1):
                    f=0
                    for x in w:f=f*j+x
                    if best is None or f<best:best=f
                lo=(Q(best,k**(len(p)-1))-Q(s,d*k))/self.den
            require(lo>0,'positivity test')
            low=lo if low is None else min(low,lo)
            high=max(high,Q(stretch*s,d*(b-a)*self.den))
        return low,high/low

def read(data,lo,hi):
    require(data and all(type(a) is int and type(d) is int and d>0 and
             all(type(x) is int for x in p) for a,d,p in data),'rational pieces')
    w=lcm(*(d for a,d,p in data))
    pp={a:[(w//d)*x for x in p] or [0] for a,d,p in data}
    require(len(pp)==len(data) and min(pp)==lo,'support or duplicate')
    return Curve(pp,hi,w)

def cross(P,Q,lo,hi,scale,flip_first=False,flip_second=False,plus=0):
    u=P.jumps(flip_first)
    v=Q.jumps(flip_second)
    n=max(map(len,u.values()))+max(map(len,v.values()))-1
    f=factorial(n)
    d=P.den*Q.den*scale*f
    delta={}
    for a,p in u.items():
        for b,q in v.items():
            if a+b<hi:
                delta[a+b]=add(delta.get(a+b,[]),product(p,q))
    t=min([lo,*delta])
    old=[0]
    pieces={}
    for a in sorted({lo,*delta}):
        jmp=[0]+[x*(f//factorial(j+1)) for j,x in enumerate(delta.get(a,[]))]
        old=add(shift(old,a-t),jmp)
        if a>=lo:
            piece=old[:]
            piece[0]+=plus*d
            pieces[a]=piece
        t=a
    return Curve(pieces,hi,d)

def residual(P,Q):
    den=P.den*Q.den
    knots=sorted(set(P.knots+Q.knots+[P.hi]))
    err=0
    for a,b in zip(knots,knots[1:]):
        p=product(P.at(a),Q.at(a))
        p[0]-=den
        err=max(err,bound_abs([v*(b-a)**j for j,v in enumerate(p)])/den)
    return err

def check(t,digits=26,quiet=False):
    u,v=t['u'],t['v']
    require(type(u) is int and type(v) is int and u>=v>=1 and gcd(u,v)==1,'primitive pair')
    A=read(t['A'],0,v)
    B=read(t['B'],0,u)
    H=read(t['H'],-v,u)
    require(H.first()==H.last()==1,'outer ends')
    order=t['order']
    require(type(order) is int and order>0,'positive order')
    a,x=A.bounds(v,order)
    b,y=B.bounds(u,order)
    h,z=H.bounds(1,order)
    g=a*b*h
    e1=residual(A,cross(B,H,0,v,u,flip_second=True))
    e2=residual(B,cross(A,H,0,u,v))
    e3=residual(H,cross(A,B,-v,u,u*v,flip_first=True,plus=1))
    eps=max(e1,e2,e3)
    r=1+Q(3,u)
    require(3*eps<g and r*eps<h,'marginal repair')
    rad=(3+(x+y+(u*u+v*v)*z)/2)*eps+(9/g+(u+v)*r*r/h)*eps**2
    require(rad<Q(1,4),'corner radius')
    c=1/(A.last()*B.last())
    lo,hi=c*(1-2*rad),c*(1+2*rad)
    if not quiet:
        print('pair',u,v,'order',t.get('order'),'K',t.get('map'),'pieces',len(A.knots),len(B.knots),len(H.knots))
        print('residuals <=',*(decimal(e,digits+4,True) for e in (e1,e2,e3)))
        show('rho',(lo,hi),digits)
    return lo,hi

def main():
    p=argparse.ArgumentParser()
    p.add_argument('trial',type=Path)
    p.add_argument('--digits',type=int,default=26)
    a=p.parse_args()
    def parse(text):
        # Read coefficients in bounded chunks even with a Python digit cap.
        s=text.lstrip('-')
        v=0
        for i in range(0,len(s),600):
            chunk=s[i:i+600]
            v=v*(10**len(chunk))+int(chunk)
        return -v if text.startswith('-') else v
    for t in json.loads(a.trial.read_bytes(),parse_int=parse):check(t,a.digits)
if __name__=='__main__':main()
