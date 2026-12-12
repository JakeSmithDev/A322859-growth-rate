"""Check histograms and support on small rectangular boards. Standard library."""
from pathlib import Path
from itertools import permutations
from fractions import Fraction as F
import argparse
from math import perm
from certify import decimal

BASE=Path('data')
def formulas(k,n,i):
    left=max(0,n-2*k+int(0<=i<k))
    if i in (-1,k) and n==2*k and k%4>1:left=1
    return set(range(left,n-k+1))

def direct(k,n):
    tab=[[0]*(n-k+1) for _ in range(k+2)]
    for cols in permutations(range(n),k):
        scores={j-i for i,j in enumerate(cols)}
        if len(scores)!=k:continue
        left=set(range(n))-set(cols)
        for i,h in enumerate(tab,-1):h[sum(j-i not in scores for j in left)]+=1
    assert tab==tab[::-1]
    return tab

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--last',type=int,default=10)
    args=p.parse_args()
    directtabs={}
    ne=0
    for k in range(1,7):
        for n in range(k,2*k+2):
            if perm(n,k)>2_000_000:continue
            rows=direct(k,n)
            for i,h in enumerate(rows,-1):
                assert {j for j,t in enumerate(h) if t}==formulas(k,n,i)
                ne+=1
            directtabs[k,n]=rows
    print('Direct support checks',ne,'on',len(directtabs),'rectangles.')
    sums={}
    for row in (BASE/'group-sums.txt').read_text(encoding='ascii').splitlines():
        if row.startswith('all '):
            k,n,_,y,_=map(int,row.split()[1:])
            sums[k,n]=y
    for (k,n),tab in directtabs.items():
        u=sum(tab[-1])
        if (k,n) in sums:assert sums[k,n]==u
        sums[k,n]=u
    rows={}
    names=['group-extend']+['group-extend'+str(k) for k in range(11,args.last+1)]
    for name in names:
        values=(BASE/(name+'.txt')).read_text(encoding='ascii').splitlines()
        assert values[0]=='k i counts_by_available_0_to_k'
        for row in values[1:]:
            k,i,*h=map(int,row.split())
            assert (k,i) not in rows and len(h)==k+1 and all(v>=0 for v in h)
            rows[k,i]=h
    assert set(rows)=={(k,i) for k in range(1,args.last+1) for i in range(-1,k+1)}
    print('k i total sum_X sum_X_squared mean_fraction variance_over_k zero')
    for k in range(1,args.last+1):
        n=2*k
        for i in range(-1,k+1):
            h=rows[k,i]
            assert h==rows[k,k-1-i] and {j for j,t in enumerate(h) if t}==formulas(k,n,i)
            if (k,n) in directtabs:assert h==directtabs[k,n][i+1]
            t=sum(h)
            assert t==sums[k,n] and 0<t<=perm(n,k)
            first=sum(j*x for j,x in enumerate(h))
            second=sum(j*j*x for j,x in enumerate(h))
            if i in (-1,k):assert first==sums[k+1,n]
            else:assert first%2==0   # Two labelled real slots with the same rule.
            if i in (k,(k-1)//2):
                print(k,i,t,first,second,decimal(F(first,t*k),11),
                      decimal(F(t*second-first**2,t*t*k),11),h[0])
    print('Verified',len(rows),'histograms including extension counts, reflection and support.')

if __name__=='__main__':main()
