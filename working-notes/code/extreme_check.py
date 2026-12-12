"""Cross-check the extrema in data/extrema.txt. Python standard library only."""
from decimal import Decimal as D, getcontext
from itertools import combinations,permutations
from pathlib import Path
from math import isqrt

getcontext().prec=65
def table(name):
    return [line.split() for line in Path('data',name+'.txt').read_text(encoding='ascii').splitlines() if line]

a={int(n):int(x) for n,x in table('counts')}
evens=[tuple(map(int,q[1:3]+q[4:6])) for q in table('block-stats') if q[0]=='max_xy']
consec={k:isqrt(u[2]) for k,u in enumerate(evens,4)}
def F(values):
    return sum(len({v-i for i,v in enumerate(q)})==len(q) for q in permutations(values))

def brute(n):
    k=(n+1)//2
    d={}
    for S in combinations(range(n),k):
        T=tuple(j for j in range(n) if j not in S)
        mask=sum(1<<j for j in S)
        x,y=F(S),F(T)
        d.setdefault(x*y,[]).append((mask,x,y))
    scores=sorted(d,reverse=True)
    print('direct',n,'max',scores[0],'witnesses (mask,F(S),F(T))',sorted(d[scores[0]]))
    assert scores[0]==(60 if n==7 else a[k]*a[n-k]) and any(x==a[k] and y==a[n-k] and m==(4**k-1)//3 for m,x,y in d[a[k]*a[n-k]])
    if n<8:return
    return [v for s in (scores[0],scores[1],scores[-1]) for v in
            (s,len(d[s]),min(m for m,_,_ in d[s] if n%2 or m&1))]

direct={n:brute(n) for n in range(2,11)}
lines=table('extrema')[1:]
assert len(lines)==29
for n,row in enumerate(lines,8):
    assert int(row[0])==n
    k=(n+1)//2
    res=list(map(int,row[1:10]))
    M,c,u,N,d,v,L,e,w=res
    if n in direct:assert res==direct[n]
    assert M==a[k]*a[n-k] and M>N>L>0
    assert L==consec[k]*consec[n-k] and w==2**k-1 and e==2
    assert u==(4**k-1)//3 and c==(4 if n==10 else 2-n%2)
    assert v.bit_count()==k and v<1<<n and (n%2 or v&1)
    assert d>=1 and (n%2 or d%2==0)
    assert row[12]==format(v,f'0{n}b')[::-1]
    if n%2==0:assert evens[k-4]==(M,u,L,w)
    gap=k*(D(M)/N).ln()
    assert abs(D(row[10])-gap)<=D('5e-13')
    assert D(row[11])==1
print('All 29 rows passed. The extra maximizing pair at n=10 is the only extra tie in 8..36.')
