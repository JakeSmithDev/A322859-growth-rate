"""Independent exact re-verification of the (1,1) trial in data/rates.json.

Written from scratch by the referee. It does NOT use the (56c) correlation
formulas or the factorial-convolution code of rate_check.py: the four
residual functions are rebuilt from the definitions of the row, column and
score integrals by bivariate polynomial substitution and exact integration.
Sup norms are bounded by the l1 norm of exact Chebyshev coefficients.
Usage: python -I verify11.py path/to/rates.json
"""
import sys, json, time
from fractions import Fraction as Q
from math import comb

def padd(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def pscale(p, c): return [c * x for x in p]
def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0: continue
        for j, b in enumerate(q): r[i + j] += a * b
    return r
def peval(p, t):
    s = 0
    for c in reversed(p): s = s * t + c
    return s
def pderiv(p): return [i * p[i] for i in range(1, len(p))] or [0]

def cheb_shifted_power(d):
    """power-basis integer coefficients of T_j(2t-1), j=0..d"""
    T = [[1], [-1, 2]]
    while len(T) <= d:
        T.append(padd(pmul([-2, 4], T[-1]), pscale(T[-2], -1)))
    return T[:d + 1]

def from_cheb(c, den, T):
    p = [0]
    for cj, Tj in zip(c, T): p = padd(p, pscale(Tj, cj))
    return [Q(x, den) for x in p]

def affine_pow_table(a0, at, aw, n):
    """(a0 + at*t + aw*w)^m as dict-of-2D lists, m=0..n ; entry [i][j] coeff of t^i w^j"""
    out = [[[Q(1)]]]
    for m in range(1, n + 1):
        prev = out[-1]
        cur = [[Q(0)] * (m + 1) for _ in range(m + 1)]
        for i, row in enumerate(prev):
            for j, c in enumerate(row):
                if c == 0: continue
                cur[i][j] += c * a0
                cur[i + 1][j] += c * at
                cur[i][j + 1] += c * aw
        out.append(cur)
    return out

def compose_bivar(q, a0, at, aw):
    """q(a0 + at t + aw w) as 2D list [i][j]"""
    n = len(q) - 1
    tab = affine_pow_table(Q(a0), Q(at), Q(aw), n)
    res = [[Q(0)] * (n + 1) for _ in range(n + 1)]
    for m, qm in enumerate(q):
        if qm == 0: continue
        for i, row in enumerate(tab[m]):
            for j, c in enumerate(row):
                if c: res[i][j] += qm * c
    return res

def integrate_w(biv, p, lo, hi):
    """int_{lo(t)}^{hi(t)} p(w) * biv(t,w) dw, lo/hi affine in t given as (c0,c1)."""
    # multiply by p(w) and antidifferentiate in w
    rows = []
    for i, row in enumerate(biv):
        prod = pmul(row, p)
        anti = [Q(0)] + [c / (k + 1) for k, c in enumerate(prod)]
        rows.append(anti)
    def at(bound):
        c0, c1 = bound
        lin = [Q(c0), Q(c1)]
        powl = [[Q(1)]]
        maxdeg = max(len(r) for r in rows)
        for _ in range(maxdeg): powl.append(pmul(powl[-1], lin))
        tot = [Q(0)]
        for i, anti in enumerate(rows):
            acc = [Q(0)]
            for k, c in enumerate(anti):
                if c: acc = padd(acc, pscale(powl[k], c))
            tot = padd(tot, [Q(0)] * i + acc)  # times t^i
        return tot
    return padd(at(hi), pscale(at(lo), -1))

def to_cheb_x(p):
    """p(t) on [0,1] -> Chebyshev coefficients in x=2t-1 on [-1,1] (exact)."""
    # substitute t=(x+1)/2
    n = len(p) - 1
    px = [Q(0)] * (n + 1)
    half = [Q(1, 2), Q(1, 2)]
    powh = [Q(1)]
    for k, c in enumerate(p):
        if k > 0: powh = pmul(powh, half)
        if c:
            for i, b in enumerate(powh): px[i] += c * b
    ch = [Q(0)] * (n + 1)
    for m, c in enumerate(px):
        if c == 0: continue
        f = c / (2 ** m)
        for k in range(m + 1):
            ch[abs(m - 2 * k)] += f * comb(m, k)
    return ch

def sup_bound(p):
    ch = to_cheb_x(p)
    return sum(abs(c) for c in ch)

def lower_bound(p):
    ch = to_cheb_x(p)
    return ch[0] - sum(abs(c) for c in ch[1:])

def dec(q, digits=40):
    s = '-' if q < 0 else ''
    q = abs(q)
    ip = q.numerator // q.denominator
    fr = q - ip
    return s + str(ip) + '.' + str((fr * 10 ** digits).numerator // (fr * 10 ** digits).denominator).zfill(digits)

def main():
    t0 = time.time()
    rows = json.load(open(sys.argv[1], encoding='ascii'))
    tr = [r for r in rows if (r['u'], r['v']) == (1, 1)][0]
    den = tr['den']
    d = len(tr['A'][0]) - 1
    T = cheb_shifted_power(d)
    A = from_cheb(tr['A'][0], den, T)
    B = from_cheb(tr['B'][0], den, T)
    Hm = from_cheb(tr['H'][0], den, T)   # H on [-1,0], argument t = s+1
    H0 = from_cheb(tr['H'][1], den, T)   # H on [0,1],  argument t = s
    print('degree', d, 'den', den)
    print('joins: Hm(0)=1', peval(Hm, 0) == 1, ' H0(1)=1', peval(H0, 1) == 1, ' Hm(1)==H0(0)', peval(Hm, 1) == peval(H0, 0))
    print('A==B coefficientwise:', tr['A'] == tr['B'], ' Hm(t)==H0(1-t):', tr['H'][0] == [c * (-1) ** j for j, c in enumerate(tr['H'][1])])
    # Row: R(t) = A(t)[ int_0^t B(w) Hm(1-t+w) dw + int_t^1 B(w) H0(w-t) dw ]
    rowint = padd(integrate_w(compose_bivar(Hm, 1, -1, 1), B, (0, 0), (0, 1)),
                  integrate_w(compose_bivar(H0, 0, -1, 1), B, (0, 1), (1, 0)))
    R = pmul(A, rowint)
    print('row done', round(time.time() - t0, 1), 's')
    # Column: C(t) = B(t)[ int_0^t A(w) H0(t-w) dw + int_t^1 A(w) Hm(1+t-w) dw ]
    colint = padd(integrate_w(compose_bivar(H0, 0, 1, -1), A, (0, 0), (0, 1)),
                  integrate_w(compose_bivar(Hm, 1, 1, -1), A, (0, 1), (1, 0)))
    C = pmul(B, colint)
    print('col done', round(time.time() - t0, 1), 's')
    # Score s=t in [0,1]: S0 = H0(t)(1 + int_0^{1-t} A(x) B(x+t) dx)
    c0 = integrate_w(compose_bivar(B, 0, 1, 1), A, (0, 0), (1, -1))
    S0 = pmul(H0, padd([Q(1)], c0))
    # Score s=t-1: Sm = Hm(t)(1 + int_{1-t}^1 A(x) B(x+t-1) dx)
    cm = integrate_w(compose_bivar(B, -1, 1, 1), A, (1, -1), (1, 0))
    Sm = pmul(Hm, padd([Q(1)], cm))
    print('score done', round(time.time() - t0, 1), 's')
    # mass cross-check: int R = int C = int (S0-H0) + int (Sm-Hm)
    def integ(p): return sum(c / (k + 1) for k, c in enumerate(p))
    mR, mC = integ(R), integ(C)
    mS = integ(padd(S0, pscale(H0, -1))) + integ(padd(Sm, pscale(Hm, -1)))
    print('masses equal exactly:', mR == mC == mS, ' mass-1 ~', float(mR - 1))
    res = {}
    for name, p in (('R', R), ('C', C), ('S0', S0), ('Sm', Sm)):
        res[name] = sup_bound(padd(p, [Q(-1)]))
        print('sup|%s-1| <=' % name, '%.6e' % float(res[name]))
    eps = max(res.values())
    # factor bounds
    mA, mB = lower_bound(A), lower_bound(B)
    mH = min(lower_bound(Hm), lower_bound(H0))
    dA, dB = sup_bound(pderiv(A)), sup_bound(pderiv(B))
    dH = max(sup_bound(pderiv(Hm)), sup_bound(pderiv(H0)))
    KA, KB, KH = dA / mA, dB / mB, dH / mH
    mG = mA * mB * mH
    print('min A,B,H >=', float(mA), float(mB), float(mH), ' m_G >=', float(mG))
    print('K_A,K_B,K_H <=', float(KA), float(KB), float(KH))
    assert 3 * eps < mG and 4 * eps < mH
    u = v = 1
    b = 1 + Q(3, u)
    lin = (3 + (KA + KB + (u * u + v * v) * KH) / 2) * eps
    quad = (9 / mG + (u + v) * b * b / mH) * eps * eps
    L = lin + quad
    print('eps =', '%.6e' % float(eps), ' L =', '%.6e' % float(L))
    A1, B1 = peval(A, 1), peval(B, 1)
    w = 1 / (A1 * B1)
    assert L < Q(1, 4)
    lo, hi = w * (1 - 2 * L), w * (1 + 2 * L)
    print('w = 1/(A(1)B(1)) =', dec(w, 45))
    print('exp(V) in [', dec(lo, 45), ',', dec(hi, 45), ']')
    print('total time', round(time.time() - t0, 1), 's')

main()
