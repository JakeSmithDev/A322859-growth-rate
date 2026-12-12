"""Small standalone, polynomial-space exact enumerator. Python standard library.

For a positive primitive pair u,v, invert the permutation first when u<v.
Each nonempty residue of the positions modulo u has its own score labels.
No data files, factorial search, or cached block counts are used.
"""
import argparse
from itertools import permutations
from math import gcd, factorial

def valid_block(n, k, allowed, v):
    if k==0:return 1
    total=0
    for subset in range(1,1<<k):
        occupied=[j for j in range(k) if subset>>j&1]
        e=[1]+[0]*k
        c={}
        for j in occupied:
            for x in range(n):
                if allowed>>x&1:
                    s=x-v*j
                    c[s]=c.get(s,0)+1
        for number in c.values():
            for j in range(k,0,-1):
                e[j]+=number*e[j-1]
        total+=(-1)**(k-len(occupied))*e[k]
    return total

def count(n,u=2,v=1):
    u,v=sorted((abs(u),abs(v)),reverse=True)
    if not u:return int(n<=1)
    if not v:return factorial(n)
    g=gcd(u,v)
    u,v=u//g,v//g
    if u>=n:return factorial(n)
    k,r=divmod(n,u)
    answer=0
    for allowed in range(1<<n):
        a=valid_block(n,k,allowed,v)
        b=valid_block(n,k+1,allowed,v) if r else 1
        answer+=(-1)**(n-allowed.bit_count())*a**(u-r)*b**r
    return answer

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--last',type=int,default=10)
    p.add_argument('--pair',nargs=2,type=int,default=[2,1])
    p.add_argument('--brute',type=int,default=8)
    o=p.parse_args()
    u,v=o.pair
    print('u v',u,v)
    for n in range(o.last+1):
        a=count(n,u,v)
        if n<=o.brute:
            b=sum(len({u*x-v*i for i,x in enumerate(t)})==n for t in permutations(range(n)))
            if a!=b:raise ArithmeticError((n,a,b))
        print(n,a,flush=True)
    print('Permutation comparison through',min(o.last,o.brute),'passed.')

if __name__=='__main__':main()
