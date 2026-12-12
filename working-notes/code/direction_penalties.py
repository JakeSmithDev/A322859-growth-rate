"""Exact distributions by direct enumeration for the positive displacements.
No reduction of integer pairs. All positive multiples of (u,v) count.
"""
import argparse
from itertools import permutations
from math import factorial,gcd

def histogram(n):
    pairs=[(u,v) for u in range(1,n) for v in range(1,n)]
    idx={p:i for i,p in enumerate(pairs)}
    affects=[[[] for _ in range(2*n-1)] for _ in range(n)]
    for x in range(1,n):
        for y in range(1,n):
            affects[x][y]=[idx[x//d,y//d] for d in range(1,gcd(x,y)+1) if not x%d and not y%d]
    # A negative column difference indexes the empty tail of the lists.
    sums=[[0]*(1+n*(n-1)//2) for _ in pairs]
    for perm in permutations(range(n)):
        X=[0]*len(pairs)
        for j,y in enumerate(perm):
            for i in range(j):
                for h in affects[j-i][y-perm[i]]:X[h]+=1
        for a,m in zip(sums,X):a[m]+=1
    total=factorial(n)
    for u,v in pairs:
        a=sums[idx[u,v]]
        assert a==sums[idx[v,u]] and sum(a)==total
        if u<v:continue
        while a[-1]==0:a.pop()
        yield u,v,a

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--last',type=int,default=9)
    o=p.parse_args()
    print('n u v counts_from_0_up')
    for n in range(2,o.last+1):
        for u,v,row in histogram(n):
            print(n,u,v,*row,flush=True)

if __name__=='__main__':main()
