"""Check the stored extrema and total product in Section 37. Python stdlib."""
from pathlib import Path
from math import comb,isqrt
from decimal import Decimal as D,getcontext

getcontext().prec=70
data=Path('data')
def rows(name):
    return [s.split() for s in (data/(name+'.txt')).read_text(encoding='ascii').splitlines() if s]

aa={int(n):int(x) for n,x in rows('counts')}
reference={(int(n),name):(int(mask),int(x)) for n,name,mask,x in rows('spot-values')}
tables=rows('block-stats')
sums=[z for z in tables if z[0]=='k']
extrema=[z for z in tables if z[0]=='max_xy']
stat=[z for z in tables if z[0]=='statistics' and z[1]!='E_X']
assert len(sums)==len(extrema)==len(stat)==15
print('k F(consecutive) F(alternating) max likelihood min likelihood')
for k,(t,r,u) in enumerate(zip(sums,extrema,stat),4):
    n,N,total,single,squares=map(int,t[1::2])
    assert n==k and N==comb(2*k,k) and total==aa[2*k]
    hi,mask,lo,lowmask=map(int,r[1:3]+r[4:6])
    assert lo>0 and lowmask==2**k-1 and lo==isqrt(lo)**2
    assert hi==aa[k]**2 and mask==(4**k-1)//3
    if k>=12:
        assert (mask,aa[k])==reference[k,'spaced']
        assert (lowmask,isqrt(lo))==reference[k,'consecutive']
    assert lo*N<=total<=hi*N and single**2<=N*squares and total<=squares
    assert abs(D(N*hi)/total-D(u[-2]))<D('1e-10')
    assert abs(D(N*lo)/total-D(u[-1]))<D('1e-10')
    assert abs(D(2*k+1)/(3*k)-D(u[9]))<D('1e-10')
    print(k,isqrt(lo),aa[k],f'{D(N*hi)/total:.10f}',f'{D(N*lo)/total:.10f}')
print('Exact product sums and the reported extremizers agree with all checks.')
