"""Count maps with distinct x-v*i on a full value interval, by nested ends.

The coefficients of the falling-factorial polynomial in the common length
are nonnegative. No inclusion-exclusion is used in their calculation.
"""
import argparse
from collections import defaultdict
from functools import lru_cache

@lru_cache(None)
def polynomial(k,v=1):
    if k<0 or v<1:raise ValueError('number of slots or step')
    coeff=[0]*(k+1)
    for total in range(k+1):
        d={(0,0):1}
        for i in range(k):
            y=defaultdict(int)
            for (l,r),z in d.items():
                if total-r<k-i:
                    y[l,r]+=z
                    free=v*i-l
                    if free>0:y[l+1,r]+=z*free
                if r<total:
                    free=v*(k-1-i)-(total-r-1)
                    if free>0:y[l,r+1]+=z*free
            d=y
        for (l,r),z in d.items():
            if r!=total:raise ArithmeticError('unfinished right end')
            coeff[k-l-r]+=z
    if coeff[k]!=1:raise ArithmeticError('leading coefficient')
    return tuple(coeff)

def evaluate(n,k,v=1):
    if k==0:return 1
    c=n-v*(k-1)
    if c<0:raise ValueError('the intervals have no common cut')
    ans=0
    fall=1
    for j,a in enumerate(polynomial(k,v)):
        ans+=fall*a
        fall*=max(c-j,0)
    return ans

def main(kmax):
    from subset_sums import valid_block
    cases=0
    for k in range(1,11):
        for v in range(1,5):
            for n in range(max(1,v*(k-1)),13):
                val=evaluate(n,k,v)
                if valid_block(n,k,(1<<n)-1,v)!=val:
                    raise ArithmeticError((n,k,v))
                cases+=1
    print('Direct slot-sum matches',cases)
    print('v k Q(2k-2) Q(2k-1) Q(2k) Q(2k+1)')
    for v in (1,2):
        for k in range(2,kmax+1):
            print(v,k,*(evaluate(n,k,v) for n in range(2*k-2,2*k+2)))
    for k in (kmax-1,kmax):
        print('Coefficients, k',k,'v 1',*polynomial(k,1))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--last',type=int,default=19)
    main(p.parse_args().last)
