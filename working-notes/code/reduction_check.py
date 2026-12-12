"""Exact tails and mean for repeated reductions, with independent small checks."""
from pathlib import Path
from fractions import Fraction as F
from certify import decimal
from insert_check import valid,reduce_child,child
DATA=Path('data')

def direct(n):
    h=[0]*(n+1)
    e=[0]*(n+1)
    def visit(p,unused,seen):
        if unused:
            for j in unused:
                s=2*j-len(p)
                if s not in seen:visit(p+(j,),unused-{j},seen|{s})
            return
        q=p
        while q:
            r=reduce_child(q)
            if not valid(r):break
            q=r
        d=n-len(q)
        h[d]+=1
        e[d]+=sum(valid(child(p,i)) for i in range(n+1))
    visit((),set(range(n)),set())
    return h,e

def main():
    cnt=dict(tuple(map(int,r.split())) for r in (DATA/'counts.txt').read_text().splitlines())
    rows=(DATA/'reduction.txt').read_text().splitlines()
    assert rows[0]=='n type numbers_by_depth_0_to_n' and len(rows)==31
    ins=(DATA/'insert.txt').read_text().splitlines()[1:]+(DATA/'insert16.txt').read_text().splitlines()[1:]
    assert len(ins)==4*16
    line,=[r for r in (DATA/'insert-bound.txt').read_text().splitlines() if r.startswith('d [')]
    lo,hi=map(F,line[3:-1].split(', '))
    assert F(59,100)<lo<hi<F(60,100) and hi-lo<F(1,10**18)
    d=(lo+hi)/2
    print('midpoint d',decimal(d,19))
    print('limit geometric P1 P2 P3 P4 mean',*[decimal(d**j,11) for j in range(1,5)],decimal(d/(1-d),11))
    print('n depth0 full_reduction P1 P2 P3 P4 mean TV_geometric')
    prev=[1]
    trials=0
    for n in range(1,17):
        h=[cnt[n]-sum(prev),*prev]
        assert min(h)>=0
        if n<=15:
            a,b=[s.split() for s in rows[2*n-1:2*n+1]]
            assert a[:2]==[str(n),'depth'] and b[:2]==[str(n),'children']
            assert list(map(int,a[2:]))==h
            e=list(map(int,b[2:]))
            assert len(e)==n+1 and min(e)>=0
            if n<=10:
                hh,ee=direct(n)
                assert h==hh and e==ee
                trials+=sum(h)
            prev=e
        a,b=[s.split() for s in ins[4*(n-1):4*n-2]]
        assert a[:2]==[str(n),'irreducible'] and b[:2]==[str(n),'reducible']
        first,second=[list(map(int,row[2:])) for row in (a,b)]
        assert sum(first)==h[0] and sum(second)==cnt[n]-h[0]
        if n<=15:
            assert sum(i*t for i,t in enumerate(first))==e[0]
            assert sum(i*t for i,t in enumerate(second))==sum(e[1:])
        tail=[F(sum(h[j:]),cnt[n]) for j in range(1,5)]
        mean=F(sum(j*t for j,t in enumerate(h)),cnt[n])
        tv=(sum(abs(F(t,cnt[n])-(1-d)*d**j) for j,t in enumerate(h))+d**(n+1))/2
        assert 0<=tv<=1
        print(n,h[0],h[-1],*[decimal(x,11) for x in [*tail,mean,tv]])
    print('depth n=16',*h)
    print('Verified reductions through 16, direct valid parents through 10:',trials)

if __name__=='__main__':main()
