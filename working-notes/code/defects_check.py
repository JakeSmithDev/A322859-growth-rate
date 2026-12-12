"""Exact checks on the score-multiplicity distributions. Standard library."""
from collections import Counter,defaultdict
from itertools import permutations,combinations
import math
from decimal import Decimal as D,getcontext
from pathlib import Path
import argparse
root=Path(__file__).resolve().parents[1]
getcontext().prec=55

def read(path):
    ans=defaultdict(dict)
    for line in path.read_text(encoding='ascii').splitlines():
        n,s,f=line.split()
        n=int(n);f=int(f)
        sig=() if s=='-' else tuple(map(int,s.split(',')))
        assert tuple(sorted(sig))==sig and all(2<=x<=(n+1)//2 for x in sig)
        assert sig not in ans[n] and sum(sig)<=n and 0<f<=math.factorial(n)
        ans[n][sig]=f
    assert sorted(ans)==list(range(max(ans)+1))
    return ans

def direct(n):
    def freq(p):
        h=Counter(2*j-i for i,j in enumerate(p))
        return tuple(sorted(x for x in h.values() if x>1))
    return Counter(freq(p) for p in permutations(range(n)))

def pair_checks(n,f):
    grouped=defaultdict(list)
    for i in range(n):
        for j in range(n):
            grouped[2*j-i].append((i,j))
    assert sum(f.values())==math.factorial(n)
    for r in range(2,(n+1)//2+1):
        lhs=sum(count*sum(math.comb(m,r) for m in sig) for sig,count in f.items())
        rhs=math.factorial(n-r)*sum(math.comb(len(u),r) for u in grouped.values())
        assert lhs==rhs
    # Count choices of two pairs with different scores and distinct rows and columns.
    touched=[[(1<<i|1<<a,1<<j|1<<b) for (i,j),(a,b) in combinations(lst,2)]
             for lst in grouped.values()]
    p=0
    for i,B in enumerate(touched):
        for A in touched[:i]:
            p+=sum(not((u&r)|(v&c)) for u,v in A for r,c in B)
    def two_pairs(sig):
        w=[math.comb(m,2) for m in sig]
        return sum(x*y for x,y in combinations(w,2))
    lhs=sum(count*two_pairs(sig) for sig,count in f.items())
    assert lhs==p*math.factorial(max(0,n-4))
    if n<=9: assert direct(n)==f

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',nargs='?',type=Path,default=root/'data/defects26.txt')
    o=p.parse_args()
    lines=(root/'data/counts.txt').read_text(encoding='ascii').splitlines()
    a={int(i):int(v) for i,v in (line.split() for line in lines)}
    sets=read(o.path)
    print('n patterns valid double triple two_doubles single_bad pair_ratio triple_ratio bad_ratio')
    for n,f in sets.items():
        pair_checks(n,f)
        assert f[()]==a[n]
        s=[f.get(k,0) for k in ((2,),(3,),(2,2))]
        h=sum(count for sig,count in f.items() if len(sig)==1)
        scale=n*f[()] or 1
        print(n,len(f),f[()],*s,h,*(f'{D(x)/scale:.12f}' for x in (s[0],s[1],h)))
    print('Checked n=0..'+str(max(sets))+', including all single-score factorial moments and pairs of distinct double scores.')
    print('All histograms through n=9 agree with full permutation enumeration.')

if __name__=='__main__':main()
