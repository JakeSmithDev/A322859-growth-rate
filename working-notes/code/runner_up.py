"""A rational certificate for the limiting gap between the two largest
distinct summands in the parity decomposition. Requires python-flint.
"""
from fractions import Fraction as F
from math import factorial,comb,lcm
from pathlib import Path
import json

from flint import fmpz_poly as P
from degree_bound import loaded
from edge import powers
from outer_check import pieces,deriv,S,times
from odd_check import factors,minus
from certify import decimal

root=Path(__file__).resolve().parents[1]
def read(name):
    return json.loads((root/'data'/(name+'.json')).read_bytes())
raw=read('refined')
green=read('green')
r=loaded(green)['diff']
deg=26
D=raw['den']*4**deg
R=green['scale']*4**deg
assert green['degree']==deg
A,B,L,M=[powers(raw[n]) for n in 'ABLM']
assert all(len(q)==deg+1 for q in (A,B,L,M))
def scalar(p):
    return P([v*4**(deg-i) for i,v in enumerate(p)])
AA,BB,LL,MM=map(scalar,(A,B,L,M))
# X=4x, Z=4z with z=2t. All polynomial coefficients have
# the indicated common denominator. Index intervals in increasing X.
X=P([0,1])
ax=AA(X)

def wedge(b,U,V):
    rows=[P() for _ in range(deg+1)]
    for (i,j),v in b.items():
        rows[i][j]=v*4**(deg-i-j)
    y=P()
    for a in reversed(rows):
        y=y*U+a(V)
    return y

def endpoints(panel,j):
    Z=2*(panel+j)
    if panel==0:
        return [0,Z//2,Z,2,2+Z//2,2+Z,4]
    return [0,Z-2,Z//2,2,Z,2+Z//2,4]

def typ(panel,p):
    # The midpoint at the fixed interior value j=1/2 certifies the
    # branch on this entire open piece, whose endpoints are known.
    j=F(1,2)
    Z=2*(panel+j)
    bounds=([0,Z/2,Z,2,2+Z/2,2+Z,4] if panel==0
            else [0,Z-2,Z/2,2,Z,2+Z/2,4])
    x=(bounds[p]+bounds[p+1])/2
    s=Z-x
    assert x!=2 and s not in [-4,-2,0,2,4]
    row=1 if x<2 else -1
    score=1 if (s%4)<2 else -1
    sf=s if score==1 else 4-s
    cell=sf//4
    a=x if row==1 else 4-x
    c=sf-4*cell
    assert 0<a<2 and 0<c<2 and a!=c
    return s<0,row,score,cell,a<c

shapes=[[typ(i,p) for p in range(6)] for i in range(2)]
N=6*deg+1
V=lcm(*range(1,N+1))

def sample(panel,j):
    Z=2*(panel+j)
    bx=BB(Z)
    ends=endpoints(panel,j)
    ans=0
    for p,(a,c) in enumerate(zip(ends,ends[1:])):
        if a==c:continue
        left,row,score,cell,above=shapes[panel][p]
        ss=Z-X
        hx=LL(ss+4) if left else MM(ss)
        pp=ax*bx*hx
        # 4 times the two arguments of the folded kernels.
        U=2*(X if row==1 else 4-X)
        W=2*((ss if score==1 else 4-ss)-4*cell)
        key='s'+str(cell)
        if above:
            kernel=wedge(r['r',key,row*score],U,W)
        else:
            kernel=wedge(r[key,'r',row*score],W,U)
        # -2 g R_rs - g^2. dx=dX/4. Denominator D^6 * R.
        f=pp*(-2*D**3*kernel-R*pp)
        assert f.degree()<N
        anti=P([0]+[int(q)*(V//(i+1)) for i,q in enumerate(f)])
        ans+=int(anti(c)-anti(a))
    return ans

def coefficients(panel):
    f=[sample(panel,i) for i in range(N+1)]
    den=factorial(N)
    result=P()
    prod=P([1])
    for i in range(N+1):
        result+=f[0]*(den//factorial(i))*prod
        f=[b-a for a,b in zip(f,f[1:])]
        prod*=X-i
    for i in (-1,N+1):
        assert int(result(i))==den*sample(panel,i)
    return result,4*V*R*D**6*den

def lower(P0,den):
    d=P0.degree()
    rat=[F(int(v),comb(d,i)) for i,v in enumerate(P0)]
    return min(sum(p*comb(j,i) for i,p in enumerate(rat[:j+1]))
               for j in range(d+1))/den

def bounds(n):
    f,_=factors(n)
    q=max(max(-a,b) for pair in f for _,_,(a,b),*_ in pair)
    av,ap,lv,lp=[pieces(v,raw['den'],n) for v in (A,deriv(A),L,deriv(L))]
    d=min(minus(times(ap[i],lv[n-1-i]),times(av[i],lp[n-1-i]))[0] for i in range(n))
    left=2*deriv(B)[0]
    assert B[0]>0
    b=F(left*S+2*raw['den'],B[0]*S-raw['den'])
    print('n',n,'max |q| <=',decimal(F(q,S),9,True),'min derivative A L >=',
          decimal(F(d,S),9),'b_prime(0) <=',decimal(b,9,True))
    assert q<2*S and d>0 and b<F('1.252')

def main():
    print('D uses two pieces of degree at most',N)
    a,x=coefficients(0)
    b,y=coefficients(1)
    assert x==y
    c=int(a(0))
    assert int(a(1))==int(b(0))
    v=F(c,x)
    print('Dhat(0) [',decimal(v,24),',',decimal(v,24,True),']')
    L1=lower(P([4*int(i) for i in list(a)[1:]]),x)
    L2=lower(20*(b-c)-3*x*(X+1),20*x)
    print('first quarter min (Dhat(t)-Dhat(0))/t >=',decimal(L1,12))
    print('next quarter min Dhat(t)-Dhat(0)-0.6t >=',decimal(L2,12))
    assert L1>F(3,5) and L2>0
    e=F(1,10**15)
    print('2D(0) [',decimal(2*v-2*e,16),',',decimal(2*v+2*e,16,True),']')
    assert F('.322')<v-e and v+e<F('.323')
    bounds(512)
    h=1+F('.68')**2
    low=F(1,2)-(2-h)*F('.626')/2
    print('one-change lower margin >=',decimal(low-F('.323'),8))
    assert low>F('.323')

if __name__=='__main__': main()
