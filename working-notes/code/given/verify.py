"""Direct checks of the finite calculations in A322859.pdf. Python 3.9+.
Use 'python3 verify.py' with unmodified results-rows.txt and results-columns.txt.
This is computational testing, not a proof assistant.
"""
import itertools
from fractions import Fraction
from math import factorial, prod
from pathlib import Path

def read_counts(filename):
    path = Path(__file__).with_name(filename)
    pairs = [tuple(map(int,line.split())) for line in path.read_text().splitlines()]
    assert [i for i, _ in pairs] == list(range(21)), "Expected indices 0 through 20"
    return [v for _, v in pairs]

def valid(p, u=2, v=1):
    # Shifting all card values and indices down by one changes all scores equally.
    return len(set(u*j - v*i for i,j in enumerate(p))) == len(p)

def marks(p, u, v):
    scores = {u*j-v*i for i,j in enumerate(p)}
    return sum(u*c-v*i in scores and c!=j for i,j in enumerate(p) for c in range(len(p)))

def lower(n,r):
    return 2*sum(n-r*d for d in range(1,n//r+1))

def bound(n,r):
    return prod(1 - Fraction(lower(n,r)*t*(n-1-t), n*(n-1)*(n-2)*(n-t)) for t in range(n))

def test_branching(n):
    # Check the mean loss formula in the proof for every valid permutation
    # and every row order. Count choices from scratch with actual sets.
    orders = list(itertools.permutations(range(n)))
    success = Fraction(0)
    for p in orders:
        if not valid(p): continue
        M = marks(p,2,1)
        total = [0]*n
        den_counts = {}
        for order in orders:
            free = set(range(n))
            used = set()
            denom = 1
            for t,i in enumerate(order):
                options = {c for c in free if 2*c-i not in used}
                assert p[i] in options
                total[t] += len(free)-len(options)
                denom *= len(options)
                free.remove(p[i])
                used.add(2*p[i]-i)
            den_counts[denom] = den_counts.get(denom,0)+1
        for t in range(n):
            assert total[t] == factorial(n-3)*M*t*(n-1-t)
        assert 6*sum(total) == factorial(n)*M
        prob = sum(Fraction(freq,den*factorial(n)) for den,freq in den_counts.items())
        assert prob*factorial(n)*bound(n,3)>=1
        success += prob
    assert success <= 1

def main():
    if not __debug__: raise SystemExit("Use normal Python with assertions enabled.")
    counts = read_counts('results-rows.txt')
    assert counts == read_counts('results-columns.txt')
    print("Both tables agree for all n from 0 to 20.")
    for n in range(10):
        assert counts[n] == sum(valid(p) for p in itertools.permutations(range(n)))
    print("Direct enumeration matches the first ten terms.")
    for n in range(3,21):
        assert counts[n] <= factorial(n)*bound(n,3)
    assert counts[4] > 3*counts[3] and counts[11] < 9*counts[10]
    print("Product bound and the two finite counterexamples check out.")
    for n in range(3,7): test_branching(n)
    print("Verified all row orders for every valid shuffle of sizes 3 to 6.")
    for u,v in [(1,1),(1,2),(2,1),(3,1),(2,3),(5,2)]:
        r=u+v
        for n in range(3,9):
            ok=0
            assert lower(n,r)*r >= n*n-n*r
            for p in itertools.permutations(range(n)):
                if not valid(p,u,v): continue
                ok += 1
                assert marks(p,u,v)>=lower(n,r)
                assert valid((n,)+p,u,v)
            assert ok<=factorial(n)*bound(n,r)
    print("Checked the mark count, extension and finite bound for six slopes through 8.")

if __name__=='__main__': main()
