"""REFEREE'S STAND-IN for the missing module edge.py (not part of the material under review).
Guessed from how rate_check.py uses the three names."""
from fractions import Fraction as Q
from math import comb
def powers(c):
    # integer coefficients of T_k(2t-1)  ->  integer monomial coefficients
    T0, T1 = [1], [-1, 2]
    out = [0]*len(c)
    for k, ck in enumerate(c):
        Tk = T0 if k == 0 else T1
        for i, x in enumerate(Tk): out[i] += ck*x
        if k >= 1:
            nxt = [0]*(len(T1)+1)
            for i, x in enumerate(T1):
                nxt[i] += -2*x; nxt[i+1] += 4*x
            for i, x in enumerate(T0): nxt[i] -= x
            T0, T1 = T1, nxt
    return out
def bound_abs(p):
    # sup |p| on [0,1] <= sum of |coefficients| in the basis T_k(2t-1)
    n = len(p)-1
    acc = [0]*(n+1)          # numerators over 4^n
    for j, c in enumerate(p):
        if c:
            w = c << (2*(n-j))
            acc[0] += w*comb(2*j, j)
            for k in range(1, j+1): acc[k] += 2*w*comb(2*j, j-k)
    return Q(sum(abs(x) for x in acc), 4**n)
def log_near_one(w, places):
    # enclosure of log w by the odd series in t=(w-1)/(w+1), 51 terms (degree 101), geometric tail
    t = (w-1)/(w+1)
    assert abs(t) < Q(1, 4)
    s = sum(2*t**j/j for j in range(1, 102, 2))
    tail = 2*abs(t)**103/(103*(1-t*t))
    return s-tail, s+tail
