"""Independent growth and reduction checks for the complete permutation."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
from itertools import permutations
from certify import decimal
import argparse
DATA=Path('data')

def valid(p):
    return set(p)==set(range(len(p))) and len({2*j-i for i,j in enumerate(p)})==len(p)

def child(p,i):
    q=[*p,len(p)]
    q[-1],q[i]=q[i],q[-1]
    return tuple(q)

def reduce_child(p):
    q=list(p)
    i=q.index(len(p)-1)
    q[-1],q[i]=q[i],q[-1]
    return tuple(q[:-1])

def formula(p):
    n=len(p)
    s={2*j-i for i,j in enumerate(p)}
    return int(n not in s)+sum(2*n-i not in s and 2*j-n not in s for i,j in enumerate(p))

def direct(n):
    h=[[0]*(n+2) for _ in range(2)]
    total=0
    for p in permutations(range(n)):
        if not valid(p):continue
        t=0
        for i in range(n+1):
            c=child(p,i)
            assert reduce_child(c)==p
            t+=valid(c)
        assert formula(p)==t
        h[int(valid(reduce_child(p)))][t]+=1
        total+=n+1
    return h,total

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--last',type=int,default=15)
    o=parser.parse_args()
    cnt=dict(tuple(map(int,line.split())) for line in (DATA/'counts.txt').read_text().splitlines())
    files=['insert']+['insert'+str(n) for n in range(16,o.last+1)]
    text=[]
    for stem in files:
        rows=(DATA/(stem+'.txt')).read_text(encoding='ascii').splitlines()
        assert rows[0]=='n type entries'
        text+=rows[1:]
    assert len(text)==4*o.last
    calls=0
    reachable=1
    print('n min max total_moves reducible d_n mean_fraction variance_per_n P_ratio TV_conditional TV_all')
    for n in range(1,o.last+1):
        parts=[]
        for i,name in enumerate(('irreducible','reducible','min','max')):
            line=text[4*(n-1)+i].split()
            assert line[:2]==[str(n),name]
            parts.append(list(map(int,line[2:])))
        h=parts[:2]
        assert all(len(row)==n+2 and min(row)>=0 for row in h)
        if n<=9:
            actual,attempts=direct(n)
            assert actual==h
            calls+=attempts
        v=[a+b for a,b in zip(*h)]
        assert sum(v)==cnt[n] and sum(h[1])==reachable and cnt[n]<=factorial(n)
        lo,hi=(a[0] for a in parts[2:])
        for t,*witness in parts[2:]:
            assert len(witness)==n and valid(witness)
            assert sum(valid(child(witness,i)) for i in range(n+1))==t
        assert set(j for j,t in enumerate(v) if t)==set(range(lo,hi+1))
        m=n//2
        assert lo==n+1-m-(n-((n-1)%2))//3
        assert hi==n+1-(m+1)//2-int(n in (4,5))
        d=F(reachable,cnt[n])
        first=sum(j*t for j,t in enumerate(v))
        second=sum(j*j*t for j,t in enumerate(v))
        w=F(first,cnt[n]*(n+1))
        var=F(second*cnt[n]-first*first,n*cnt[n]**2)
        ratio=F(cnt[n+1],cnt[n]*(n+1))
        cond=sum(abs(1-F(j*cnt[n],first))*t for j,t in enumerate(v))/(2*cnt[n])
        alltv=(1-F(first,cnt[n+1])+sum(abs(1-F(j*cnt[n],cnt[n+1]))*t
                                         for j,t in enumerate(v)) /cnt[n])/2
        assert cond>=0 and 0<=1-F(first,cnt[n+1])<=alltv<=1
        assert first<=cnt[n+1]
        print(n,lo,hi,first,reachable,*[decimal(a,11) for a in (d,w,var,ratio,cond,alltv)])
        reachable=first
    print('Verified',o.last,'insertion histograms and',calls,'direct moves through n=9.')
    print('Reducible at n =',o.last+1,':',reachable,'of',cnt[o.last+1])
if __name__=='__main__':main()
