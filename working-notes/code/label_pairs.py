"""Exact score-pair comparisons using the integer totals from label_marks.py."""
import argparse
from fractions import Fraction as F
from itertools import permutations
from math import isqrt,prod
from pathlib import Path

def selections(n):
    """Zero-based board and scores. Return scores, then shifted vacancy tests."""
    assert n%2==0 and 4<=n<=22
    m=n//2
    d=isqrt(n)
    pairs=[(m-2,m),(m-1,m),(0,n),(0,n-1),(-m,3*m),(-m,3*m-1)]
    center=[2*j for j in range((m-d)//2,(m-d)//2+d)]
    mixed=list(range((n-d)//2,(n-d)//2+d))
    rows=[list(p) for p in pairs]+[center,mixed]
    def mask(v):
        return sum(1<<(m-1+(s+1)//2) for s in v)
    split=lambda v:tuple(mask([s for s in v if s%2==b]) for b in (0,1))
    combined=[split(v) for v in rows]
    tests=sorted(set([0]+[w for z in combined for w in z]+[mask([s]) for v in pairs for s in v]))
    assert len(tests)<=16 and tests[-1]<1<<(3*m-1)
    return rows,tests,combined

def brute(n,tests):
    m=n//2
    result=[[0]*len(tests) for _ in tests]
    for p in permutations(range(n)):
        scores=[2*x-i for i,x in enumerate(p)]
        if len(set(scores))!=n:continue
        z=[sum(1<<(m-1+(s+1)//2) for s in scores[b::2]) for b in (0,1)]
        for i,t in enumerate(tests):
            if z[0]&t:continue
            for j,u in enumerate(tests):
                if z[1]&u==0:result[i][j]+=1
    return result

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--file',type=Path,default=Path('data/label-marks.txt'))
    cli.add_argument('--last',type=int,default=22)
    o=cli.parse_args()
    tab=dict(tuple(map(int,x.split())) for x in Path('data/counts.txt').read_text().splitlines() if x.strip())
    hist={(int(z[0]),int(z[1])):list(map(int,z[2:])) for z in
           (line.split() for line in Path('data/label-hist.txt').read_text().splitlines()) if z}
    it=iter(o.file.read_text().splitlines())
    both={int(row[0]):int(row[3]) for row in
          (x.split() for x in Path('data/moments.txt').read_text().splitlines()[1:] if x.strip())}
    checked=seen=brutechecked=corners=0
    print('n event scores vacancy_count total exact_nCov_or_vacancy_ratio decimal')
    for n in range(4,o.last+1,2):
        m=n//2
        total=tab[n]
        rows,tests,combined=selections(n)
        assert list(map(int,next(it).split()))==[n]+tests
        a=[list(map(int,next(it).split())) for _ in tests]
        assert all(len(v)==len(tests) for v in a)
        assert [list(x) for x in zip(*a)]==a
        assert a[0][0]==total
        assert all(0<=x<=min(a[i][0],a[0][j]) for i,v in enumerate(a) for j,x in enumerate(v))
        if n<=8:
            assert a==brute(n,tests)
            brutechecked+=len(tests)**2
        # Reconstruct all single-class vacancy counts from overlapping histograms.
        base={}
        for j,window in enumerate((range(m),range(1-m,1),range(m,2*m),range(1-m,2*m+1,3))):
            bins=hist[n,j]
            bits=[1<<(m-1+q) for q in window]
            for mask in tests+bits:
                if mask&~sum(bits):continue
                idx=sum(1<<i for i,b in enumerate(bits) if b&mask)
                good=sum(x for z,x in enumerate(bins) if z&idx==0)
                if mask in base:assert base[mask]==good
                base[mask]=good
        for i,t in enumerate(tests):
            if t in base:
                assert base[t]==a[i][0]
                checked+=1
        for u,(v,(e,f)) in enumerate(zip(rows,combined)):
            value=a[tests.index(e)][tests.index(f)]
            b=prod(base[1<<(m-1+(s+1)//2)] for s in v)
            if u==3 and n+2 in both:
                assert value==both[n+2]
                corners+=1
            if u<6:
                r=F(n*(total*value-b),total**2)
                name=('center','0_1','outer')[u//2]+('_opposite' if u%2 else '_same')
            else:
                r=F(value*total**(len(v)-1),b)
                name='single' if u==6 else 'mixed'
            print(n,name,','.join(map(str,v)),value,total,r,'%.12f'%float(r))
        seen+=len(tests)**2
    assert not list(it)
    print('Checked vacancy matrices',seen,'entries, histogram checks',checked,'brute entries',brutechecked,'two-corner checks',corners)

if __name__=='__main__':main()
