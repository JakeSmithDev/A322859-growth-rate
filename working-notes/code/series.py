"""Formal expansion in the multiplier of the section integral.

All powers, integrations, products, and reparametrizations are rational.
Use series_check.py for the error at a single point, independently of
any radius of convergence. Requires python-flint for exact polynomials.
"""
import argparse
from bisect import bisect_right
from functools import cache
import json
from math import factorial,gcd
from pathlib import Path
from flint import fmpq_poly as Poly,fmpq as Q,fmpz as Z

@cache
def fac(k):return Z(factorial(k))

class Pieces:
    # Polynomials on [a,b], in powers of x-a. Store a zero at the right
    # endpoint for forming jumps of the zero extension.
    def __init__(self,values):
        self.knots=tuple(sorted(values))
        self.pp=values
        self.left,self.right=self.knots[0],self.knots[-1]
        assert self.left<self.right and not values[self.right]
        self._jumps=None
    def at(self,x):
        a=self.knots[bisect_right(self.knots,x)-1]
        assert a<=x<self.right
        return self.pp[a] if a==x else self.pp[a](Poly([x-a,1]))
    def endpoint(self):
        a=self.knots[-2]
        return self.pp[a](self.right-a)
    def integral(self):
        return sum(self.pp[a].integral()(b-a) for a,b in zip(self.knots,self.knots[1:]))
    def jumps(self,flip):
        if self._jumps is None:
            res=[{},{}]
            t=self.left
            p=Poly()
            for a in self.knots:
                d=self.pp[a]-p(Poly([a-t,1]))
                if d:
                    vals=[x*fac(i) for i,x in enumerate(d.coeffs())]
                    res[0][a]=Poly(vals)
                    res[1][-a]=Poly([-v if i%2==0 else v for i,v in enumerate(vals)])
                p,t=self.pp[a],a
            self._jumps=res
        return self._jumps[int(flip)]
    def encode(self):
        out=[]
        for a in self.knots[:-1]:
            p=self.pp[a]
            out.append([a,int(p.denom()),[int(x) for x in p.numer().coeffs()]])
        return out
    def __neg__(self):
        return Pieces({a:-p for a,p in self.pp.items()})
    def constant_shift(self,c):
        return Pieces({a:p+c if a<self.right else p for a,p in self.pp.items()})

def const(lo,hi,n=1):
    return Pieces({lo:Poly([n]),hi:Poly()})

def convolve(F,G,n,lo,hi,scale,*,flip=False,reflect_g=False,min_second=0):
    # Coefficient of z^n in F*G (with optional reflection of F).
    acc={}
    for j in range(min_second,n+1):
        for a,p in F[n-j].jumps(flip).items():
            for b,q in G[j].jumps(reflect_g).items():
                if a+b<hi:acc[a+b]=acc.get(a+b,Poly())+p*q
    # Recover the actual polynomials from their derivative jumps.
    result={lo:Poly(),hi:Poly()}
    t=min([lo,*acc])
    old=Poly()
    for a in sorted({lo,*acc}):
        step=acc.get(a,Poly())
        inc=Poly([0]+[v/(fac(i+1)*scale) for i,v in enumerate(step.coeffs())])
        old=old(Poly([a-t,1]))+inc
        t=a
        if a>=lo and (a==lo or inc):result[a]=old
    return Pieces(result)

def negative_product(F,G,n,*,positive_second=False):
    products=[(F[n-i],G[i]) for i in range(int(positive_second),n+1)]
    knots=set()
    for f,g in products:knots.update(f.knots,g.knots)
    hi=products[0][0].right
    return Pieces({a:-sum((f.at(a)*g.at(a) for f,g in products),Poly()) if a<hi
                   else Poly() for a in sorted(knots)})

def add_series(F,w):
    knots=sorted(set().union(*(t.knots for t in F)))
    out={knots[-1]:Poly()}
    for a in knots[:-1]:
        out[a]=sum((c*p.at(a) for p,c in zip(F,w,strict=True)),Poly())
    return Pieces(out)

def verify_structure(P,degree,height,locations,field,j):
    if any(t not in locations[height] for t in P.knots):
        raise ArithmeticError(('unexpected break',field,j))
    for a,b in zip(P.knots,P.knots[1:]):
        if P.pp[a].degree()>degree:raise ArithmeticError(('unexpected degree',field,j))
        if b!=P.right and P.pp[a](b-a)!=P.pp[b][0]:raise ArithmeticError(('jump',field,j))

def coefficients(u,v,N):
    A,B,H=[const(0,v)],[const(0,u)],[const(-v,u)]
    D,R,C=[],[const(0,v)],[const(0,u)]
    corner=[Q(1)]
    rate=[Q(1)]
    # All distinct linear combinations within the relevant range.
    weights={}
    for i in range(-2*N-1,2*N+2):
        for j in range(-2*N-1+abs(i),2*N+2-abs(i)):
            h=abs(i)+abs(j)
            k=i*u+j*v
            if -v<=k<=u:weights[k]=min(weights.get(k,h),h)
    where=[{k for k,h in weights.items() if h<=l} for l in range(2*N+2)]
    for j in range(1,N+1):
        D.append(convolve(A,B,j-1,-v,u,v,flip=True))
        H.append(negative_product(H,D,j-1))
        C.append(convolve(A,H,j,0,u,v,min_second=1))
        B.append(negative_product(B,C,j,positive_second=True))
        R.append(convolve(B,H,j,0,v,u,reflect_g=True,min_second=1).constant_shift(B[j].integral()/u))
        A.append(negative_product(A,R,j,positive_second=True))
        if A[-1].integral()!=0:raise ArithmeticError(('row gauge',j))
        for P,d,h,key in [(A,2*j,2*j+1,'A'),(B,2*j,2*j+1,'B'),(H,2*j-1,2*j,'H')]:
            verify_structure(P[-1],d,h,where,key,j)
        if H[j].pp[-v][0] or H[j].endpoint():raise ArithmeticError(('score endpoints',j))
        corner.append(sum(A[k].endpoint()*B[j-k].endpoint() for k in range(j+1)))
        rate.append(-sum(corner[k]*rate[j-k] for k in range(1,j+1)))
    return (A,B,H),rate

def averaging(n,K,u):
    # z(x) = sum_{l=1}^K x^l/l /(u H_K). Evaluate at x=1 after
    # truncating degree n. Only powers <= n can contribute.
    if K==1:return [Q(1,u**i) for i in range(n+1)]
    f=Poly([0]+[Q(1,l) for l in range(1,K+1)])
    f=f/(f(1)*u)
    p=Poly([1])
    w=[Q(1)]
    for _ in range(n):
        p=(p*f).truncate(n+1)
        w.append(p(1))
    return w

def trial(u,v,n,K,series):
    P,rate=series
    w=averaging(n,K,u)
    trial={'u':u,'v':v,'order':n,'map':K}
    for F,key in zip(P,'ABH'):
        trial[key]=add_series(F[:n+1],w).encode()
    return trial,sum(q*r for q,r in zip(w,rate[:n+1],strict=True))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--order',type=int,default=12)
    p.add_argument('--u',type=int,default=2)
    p.add_argument('--v',type=int,default=1)
    p.add_argument('--maps',type=int,nargs='+',default=[1])
    p.add_argument('--save',type=Path)
    p.add_argument('--each',type=int,default=0)
    p.add_argument('--terms',type=int,default=10)
    args=p.parse_args()
    u,v,n=args.u,args.v,args.order
    if not (u>=v>=1 and gcd(u,v)==1 and n>=1 and min(args.maps)>0):
        p.error('requires a positive primitive pair in descending order and positive orders')
    print('u',u,'v',v,'order',n,flush=True)
    series=coefficients(u,v,n)
    P,r=series
    print('checked A mean, degrees, locations, joins and vacancy ends')
    print('numbers of pieces at final order',*(len(F[-1].knots)-1 for F in P))
    print('j  rate coefficient in z')
    for i,x in enumerate(r[:args.terms+1]):print(i,x)
    cases=sorted({n} | (set(range(args.each,n+1,args.each)) if args.each else set()))
    trials=[]
    print('order  K  scalar partial sum (floor to 26 places)')
    for j in cases:
        for K in args.maps:
            t,a=trial(u,v,j,K,series)
            trials.append(t)
            b=int(a.numerator)*10**26//int(a.denominator)
            print(j,K,('-' if b<0 else '')+str(abs(b)//10**26)+'.'+str(abs(b)%10**26).zfill(26))
    if args.save:
        args.save.write_text(json.dumps(trials,separators=(',',':'))+'\n',encoding='ascii')

if __name__=='__main__':main()
