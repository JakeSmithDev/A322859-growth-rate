"""Standard-library checks for exact occupancy histograms. Use from project root."""
import argparse
from fractions import Fraction as F
from itertools import permutations
from math import isqrt
from pathlib import Path


def lists(n):
    m=n//2
    return [[2*q-n%2 for q in seq] for seq in
            (range(m),range(1-m,1),range(n-m,n),range(1-m,2*m+1,3))]


def brute(n):
    out=[[0]*(1<<(n//2)) for _ in range(4)]
    use=lists(n)
    for p in permutations(range(n)):
        scores={2*v-i for i,v in enumerate(p)}
        if len(scores)!=n:continue
        for a,row in zip(out,use):
            a[sum(1<<i for i,s in enumerate(row) if s in scores)]+=1
    return out


def project(a,lo,d):
    out=[0]*(1<<d)
    for i,x in enumerate(a):
        out[(i>>lo)&((1<<d)-1)]+=x
    return out


def independent(n,a):
    m=len(a).bit_length()-1
    assert len(a)==1<<m
    q=[1]
    for i in range(m):
        z=sum(x for j,x in enumerate(a) if (j>>i)&1)
        q=[x*(n-z) for x in q]+[x*z for x in q]
    assert sum(q)==n**m
    return q


def measures(a):
    d=len(a).bit_length()-1
    t=sum(a)
    q=independent(t,a)
    base=t**(d-1)
    assert q[0]
    tv=F(sum(abs(x*base-y) for x,y in zip(a,q)),2*t*base)
    rel=F(a[0]*base,q[0])
    assert 0<=tv<=1
    assert abs(F(a[0],t)-F(q[0],t*base))<=tv
    return tv,rel


def decimal(x,digits=10):
    a,b=x.numerator,x.denominator
    # Positive quantities, round ties upward.
    z=(2*a*10**digits+b)//(2*b)
    return f'{z//10**digits}.{z%10**digits:0{digits}d}'


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--file',type=Path,default=Path('data/label-hist.txt'))
    p.add_argument('--last',type=int,default=22)
    o=p.parse_args()
    tab=dict(tuple(map(int,x.split())) for x in Path('data/counts.txt').read_text().splitlines() if x.strip())
    moments={int(row[0]):tuple(map(int,row[2:5])) for row in
             (x.split() for x in Path('data/moments.txt').read_text().splitlines()[1:] if x.strip())}
    hist={}
    for row in o.file.read_text().splitlines():
        n,j,*v=map(int,row.split())
        if n>o.last:continue
        assert (n,j) not in hist and j in range(4)
        assert len(v)==1<<(n//2) and min(v)>=0 and sum(v)==tab[n]
        hist[n,j]=v
    assert set(hist)=={(n,j) for n in range(4,o.last+1) for j in range(4)}
    print('n type d TV exactTV P(all_vacant)/product exactRatio all_vacant total')
    bins=overlap=central=corners=0
    for n in range(4,o.last+1):
        m=n//2
        if n<=9:assert [hist[n,j] for j in range(4)]==brute(n)
        marg={}
        for j,indices in enumerate(lists(n)):
            v=hist[n,j]
            bins+=len(v)
            for i,s in enumerate(indices):
                t=sum(x for z,x in enumerate(v) if (z>>i)&1)
                for k in {s,2*m-s}:
                    if k in marg:
                        assert t==marg[k]
                        overlap+=1
                    marg[k]=t
            if j==2:
                mirror=[int(f'{z:0{m}b}'[::-1],2) for z in range(1<<m)]
                assert [v[l] for l in mirror]==hist[n,1]
            last=None
            for d in sorted({min(2,m),isqrt(n),m}):
                lo=(m-d)//2 if j in (0,3) else 0 if j==1 else m-d
                a=project(v,lo,d)
                tv,rel=measures(a)
                if last is not None:assert last<=tv
                last=tv
                print(n,['center','left','right','spread'][j],d,decimal(tv),
                      tv,decimal(rel),rel,a[0],tab[n])
        assert set(marg)==set(range(2-2*m-n%2,2*n-n%2,2))
        assert sum(marg.values())==m*tab[n]
        if not n%2:assert marg[2*n-2]==tab[n-1]
        if n+1 in moments:
            assert tab[n]-marg[-(n%2)]==moments[n+1][0]
            corners+=1
        s=(n-1)//2
        if s in marg:
            assert marg[s]==moments[n][2]
            central+=1
        print('marginals',n,*[f'{s}={marg[s]}' for s in sorted(marg)])
    print('Checked label bins',bins,'overlaps',overlap,'central moment tests',central,'corner tests',corners,
          'direct permutation checks through',min(9,o.last))


if __name__=='__main__':main()
