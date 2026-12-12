"""Numerical test of the referee's reconstruction of the missing identity (21a):
for positive A,B,H with H(-v)=H(u)=1 and G=A(x)B(y)H(uy-vx),
 D := -1 - int log A - int log B - int log H + int G + int H - (u+v)
    = -log(A(1)B(1)) + (R(1)-1) + (C(1)-1) - (int G - 1)
      - int x a'(R-1) - int y b'(C-1) - int s h'(S-1),
with R,C the row/column integrals, S = H + T_{u,v}G, a=log A etc.
Arbitrary (non-optimal) factors are used, so all residual terms are O(1).
"""
import numpy as np
xg, wg = np.polynomial.legendre.leggauss(80)
def gl(f, a, b, pieces=None):
    pts = [a] + sorted(pieces or []) + [b]
    tot = 0.0
    for lo, hi in zip(pts[:-1], pts[1:]):
        if hi <= lo: continue
        x = (hi - lo) / 2 * xg + (hi + lo) / 2
        tot += (hi - lo) / 2 * np.sum(wg * f(x))
    return tot

def test(u, v):
    a = lambda x: 0.3 * np.sin(2 * x) + 0.1 * x
    da = lambda x: 0.6 * np.cos(2 * x) + 0.1
    b = lambda y: 0.2 * np.cos(3 * y) - 0.4
    db = lambda y: -0.6 * np.sin(3 * y)
    q = lambda s: -0.5 * (s + v) * (u - s) / (u * v) * (1 + 0.1 * s)
    dq = lambda s: -0.5 / (u * v) * ((u - s) * (1 + 0.1 * s) - (s + v) * (1 + 0.1 * s) + 0.1 * (s + v) * (u - s))
    A, B, H = (lambda x: np.exp(a(x))), (lambda y: np.exp(b(y))), (lambda s: np.exp(q(s)))
    G = lambda x, y: A(x) * B(y) * H(u * y - v * x)
    def R(x): return np.array([gl(lambda y: G(xx, y), 0, 1, [ (v*xx)/u + k/u for k in range(-v, u+1) if 0 < (v*xx + k)/u < 1]) for xx in np.atleast_1d(x)])
    def C(y): return np.array([gl(lambda x: G(x, yy), 0, 1, [ (u*yy - k)/v for k in range(-v, u+1) if 0 < (u*yy - k)/v < 1]) for yy in np.atleast_1d(y)])
    def TG(s):
        out = []
        for ss in np.atleast_1d(s):
            lo, hi = max(0.0, -ss / v), min(1.0, (u - ss) / v)
            out.append(gl(lambda x: G(x, (ss + v * x) / u), lo, hi) / u if hi > lo else 0.0)
        return np.array(out)
    brk = sorted(set([0.0, float(u - v)]) - {float(-v), float(u)})
    mass = gl(lambda x: R(x), 0, 1)
    D = (-1 - gl(a, 0, 1) - gl(b, 0, 1) - gl(q, -v, u) + mass + gl(H, -v, u) - (u + v))
    S = lambda s: H(s) + TG(s)
    rhs = (-(a(1.0) + b(1.0)) + (R(1.0)[0] - 1) + (C(1.0)[0] - 1) - (mass - 1)
           - gl(lambda x: x * da(x) * (R(x) - 1), 0, 1)
           - gl(lambda y: y * db(y) * (C(y) - 1), 0, 1)
           - gl(lambda s: s * dq(s) * (S(s) - 1), -v, u, brk))
    print('(u,v)=(%d,%d): D=%.14f  identity RHS=%.14f  diff=%.2e  (|R(1)-1|=%.3f, mass-1=%.3f)'
          % (u, v, D, rhs, D - rhs, abs(R(1.0)[0] - 1), mass - 1))

for uv in [(1, 1), (2, 1), (3, 2), (1, 3), (5, 3)]:
    test(*uv)
