"""Exact checks on the ordinary diagonal rate and endpoint slope, Section 41.
Uses only the Python standard library. The witness need not be regenerated.
"""
import argparse,json
from math import factorial
from fractions import Fraction as Rat
from pathlib import Path
from edge import powers,bound_abs
from certify import require,decimal,show,product,add,rev

def verify(path,places=70):
    t=json.loads(path.read_text(encoding='ascii'))
    S,a,l=t['den'],t['A'],t['L']
    d=len(a)-1
    require(type(S) is int and S>0 and d>=1 and len(l)==len(a)
            and all(type(z) is int for z in a+l),'dimensions')
    print('degree',d)
    delta=sum(map(abs,a[1:]))
    lo,hi=Rat(a[0]-delta,S),Rat(a[0]+delta,S)
    slope=Rat(2*sum(k*k*abs(x) for k,x in enumerate(a)),S)
    show('U range',(lo,hi),12)
    print('U derivative absolute bound',decimal(slope,12,True))
    require(1<=lo<=hi<=3 and slope<=10,'range of trial')
    A,L=map(powers,(a,l))
    require(A==rev(A) and sum(L)==S,'symmetry or outer endpoint')
    fact=[factorial(j) for j in range(2*d+2)]
    F=fact[-1]
    def corr(p,q):
        m=product([v*fact[i] for i,v in enumerate(p)],
                  [v*fact[j] for j,v in enumerate(rev(q))])
        return rev([0]+[v*(F//fact[i+1]) for i,v in enumerate(m)])
    Q=corr(L,A)
    R=product(A,add(Q,rev(Q)))
    V=product(L,add([F*S*S],corr(A,A)))
    den=F*S**3
    eps=Rat(0)
    for name,u in zip(['row','score'],[R,V]):
        e=bound_abs(add(u,[-den]))/den
        print(name,'residual <=',decimal(e,145,True))
        eps=max(eps,e)
    require(eps<Rat(1,10**10),'residual too large')
    D=product(A,[j*L[j] for j in range(1,len(L))])
    sigma=sum(Rat(v,i+1) for i,v in enumerate(D))*A[0]/S**3
    rho=Rat(S*S,A[0]**2)
    for nm,x,r in [('rho_11',rho,1026060),('sigma',sigma,4000000),
                   ('2sigma',2*sigma,8000000)]:
        low,high=x-r*eps,x+r*eps
        show(nm,(low,high),places+5)
        require(round(low,places)==round(high,places),'use fewer places')
        print(nm,'rounded to',places,'places =',decimal(round(low,places),places))
    require(Rat('0.655453185868344815')<=rho-1026060*eps and
            rho+1026060*eps<=Rat('0.655453185868347410'),'diagonal rate mismatch')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',nargs='?',type=Path,
                   default=Path(__file__).resolve().parents[1]/'data'/'diagonal-edge.json')
    p.add_argument('--places',type=int,default=70)
    q=p.parse_args()
    verify(q.path,q.places)
