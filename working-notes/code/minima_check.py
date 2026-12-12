"""Checks on the lowest two values for each size in data/minima.txt.
Cross-check against the count table, extrema, and direct small cases.
"""
from decimal import Decimal as D,getcontext
from itertools import combinations,permutations
from pathlib import Path

getcontext().prec=65
root=Path(__file__).resolve().parents[1]/'data'
def table(name):
    return [s.split() for s in (root/(name+'.txt')).read_text(encoding='ascii').splitlines() if s]
a={int(n):int(v) for n,v in table('counts')}
ext={int(s[0]):tuple(map(int,s[7:10])) for s in table('extrema')[1:]}
def F(q):
    return sum(len({x-i for i,x in enumerate(p)})==len(p) for p in permutations(q))
def results(n):
    k=(n+1)//2
    ls={kind:{} for kind in ['both','larger','smaller']}
    tot=0
    for S in combinations(range(n),k):
        T=[j for j in range(n) if j not in S]
        m=sum(1<<j for j in S)
        u,v=F(S),F(T)
        tot+=u*v
        h=m^((1<<n)-1)
        for label,mask,val in [('both',m,u*v),('larger',m,u),('smaller',h,v)]:
            ls[label].setdefault(val,[]).append(mask)
    assert tot==a[n]
    return {k:tuple(z for val,ms in sorted(v.items())[:2] for z in (val,len(ms),min(ms)))
            for k,v in ls.items()}
small={n:results(n) for n in range(8,12)}
seen={}
V={}
for s in table('minima')[1:]:
    n=int(s[0])
    kind=s[1]
    k,tot,u,c,h,v,b,m=map(int,s[2:10])
    assert 8<=n<=36 and tot==a[n] and k==(n+int(kind!='smaller'))//2 and 0<u<v
    assert h==(1<<k)-1 and m==h+(1<<(k-1))
    assert s[11]==format(m,f'0{n}b')[::-1]
    assert abs(k*(D(v)/u).ln()-D(s[10]))<=D('5e-13')
    if n in small:assert small[n][kind]==(u,c,h,v,b,m)
    assert (n,kind) not in seen
    seen[n,kind]=u,v
    if kind=='both':
        assert (u,c,h)==ext[n] and c==b==2
    else:
        assert c==n-k+1 and b==2*(n-k)
        assert V.setdefault(k,(u,v))==(u,v)
assert set(V)==set(range(4,19))
assert set(seen)=={(n,kind) for n in range(8,37) for kind in
                   (['both','larger','smaller'] if n%2 else ['both','larger'])}
for n in range(8,37):
    k=(n+1)//2
    assert seen[n,'both']==tuple(x*y for x,y in zip(V[k],V[n-k]))
for k in range(4,19):
    print('k',k,'consecutive',V[k][0],'one outer shift',V[k][1])
print('Checked all',len(seen),'rows at n=8..36, including direct enumeration at n=8..11.')
