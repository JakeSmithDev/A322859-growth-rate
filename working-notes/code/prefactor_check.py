"""Verify the inequalities in Section 42 from the stored prefactor enclosures.
Standard-library arithmetic. Rerun prefactor.py to reconstruct the inputs.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import gcd
from certify import decimal,exponential,require

# Small slopes.
DATA=Path(__file__).resolve().parents[1]/'data'
def intervals():
    b={}
    for s in (DATA/'prefactor.txt').read_text(encoding='ascii').splitlines():
        if s.startswith('C '):
            _,u,v,lo,hi,*_=s.split()
            key=int(u),int(v)
            require(key not in b,'duplicate key')
            b[key]=Q(lo[1:-1]),Q(hi[:-1])
    return b

C=intervals()
keys=[(u,v) for u in range(1,11) for v in range(1,u+1) if gcd(u,v)==1]
require(set(keys)==set(C),'expected every primitive pair through 10')
target=[(2,1),(1,1),(3,1),(3,2)]
order=sorted(C,key=C.__getitem__)
require(order[:4]==target and all(C[a][1]<C[b][0] for a,b in zip(order,order[1:])),'ordering')
require(C[2,1][0]<Q('1.582273095318854536089736') and C[2,1][1]>Q('1.582273095318854537039101'),'special check')
for u,v in keys:
    x,y=C[u,v]
    lo=exponential(Q(1,2)-Q(1,8*u))[1]
    hi=exponential(Q(1,2)-Q(1,30*u))[0]
    require(lo<x<y<hi,'global band')
    require(y-x<Q(2,10**7),'interval width')
    if u>=4:require(x>Q(161,100),'other slopes')
    print(u,v,decimal(x,7),decimal(y,7,True),'band margins >=',
          decimal(x-lo,8),decimal(hi-y,8))
require(exponential(Q(1,2)-Q(1,8*11))[0]>Q(161,100),'large slopes')
print('First four distinct pairs in order:',order[:4])
print('All 32 finite pairs meet the asserted bounds.')

# Arithmetic for the uniform comparison.
h=Q(1,11)
z=Q('0.304')
D=Q('0.028')
J=Q('0.106')
require((1+(1-h)**(-2))/(8*(1-h))<=z and h*z<=D,'delta bound')
require(Q(1,90)<J*J,'linear remainder')
require((1-h)**(-2)-1<=Q('.21') and Q('1.71')*D<Q('.048'),'cross block residual')
require(Q('1.048')**2+z**2+2*z*Q('.298')<Q('1.374'),'mixed block')
m=h+(1-h)*(z*h)
require(m/(3*(1-m))<=Q('.044'),'log tail')
require(2*J*D+6*D**2<Q('.011') and 4*D*(Q(1,4)+J)+12*D**2<=Q('.05'),'U and b')
l=-Q(3,16)-h*(J**2/(1-h-2*D/3)+Q(2,3))
require(l>-Q(1,4),'lower scaled bound')
print('Lower bound for (2 log C - 1) u:',decimal(l,12))
require(Q(1,12)+Q('.044')/6-Q('1.088')/66>0 and z**2<Q('.093'),'convexity')
for t in (Q(0),Q(1)):
    B=Q('1.374')-t/2-Q(3,2)*(1-t/3-Q('.014'))**2
    L=(2+t-t*t)/12
    A=Q(5,3)-5*t/6+t*t/6
    x=-L+Q('.011')+Q('.093')/11+Q('.044')*(A+Q('.05'))+Q('1.088')*max(0,B)/11
    require(x<(-Q('.071') if not t else -Q('.077'))<-Q(1,15),'upper scaled bound')
    print('Endpoint upper bound at',t,decimal(x,12,True))
print('The large-u inequalities passed.')
