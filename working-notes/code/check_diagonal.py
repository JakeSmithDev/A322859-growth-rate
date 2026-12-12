"""Reproduce the finite arithmetic for the primitive (1,1) extension."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from seed import integrate,mul,plus,excess
from certify import require,series_log,show,exponential,decimal

def powers(p):
    d=len(p)-1
    return [comb(d,k)*sum((-1)**(k-i)*comb(k,i)*p[i] for i in range(k+1))
            for k in range(d+1)]

def check(path):
    vals=[list(map(int,r.split())) for r in path.read_text(encoding='ascii').splitlines()]
    require(len(vals)==17 and all(len(x)==2 for x in vals),'shape')
    A,L=[[F(i,10**10) for i in col] for col in zip(*vals)]
    require(A==A[::-1],'symmetry')
    require(F(123,100)<min(A)<=max(A)<F(197,100),'A')
    require(F(266,1000)<min(L)<=max(L)==1,'H')
    show('A coefficients',(min(A),max(A)),10)
    show('H coefficients',(min(L),max(L)),10)
    q=integrate(L,A)
    row=mul(A,plus(q,q[::-1]))
    score=mul(L,[1+x for x in integrate(A,A)])
    require(len(row)==len(score)==50,'degree')
    print('outward ceilings of maxima x 10^12 (row, score):',excess(row),excess(score))
    eps=F(max(excess(row),excess(score)),10**12)
    require(eps<6*F(1,10**9),'residual')
    mass=sum(row)/len(row)
    require(mass==2*(sum(score)/len(score)-sum(L)/len(L)),'mass identity')
    # Integrate full trial dual. Score interval has length 2.
    z=mass+2*sum(L)/len(L)-3
    err=F(0)
    for p,c in ((A,F(8,5)),(L,F(16,25))):
        t,e=series_log(powers(p),c,(min(p),max(p)),K=112)
        z-=2*t
        err+=2*e
    gap=155*eps**2
    print("repair gap <=",decimal(gap,23,True))
    print("log series error <=",decimal(err,27,True))
    l,h=z-err-gap,z+err
    show('V_1,1',(l,h),18)
    show('exp(V_1,1)',(exponential(F(decimal(l,23)))[0],
                       exponential(F(decimal(h,23,True)))[1]),18)
    print('All diagonal checks passed.')

if __name__=='__main__':
    check(Path(__file__).resolve().parents[1]/'data'/'diagonal.txt')
