"""Independent exact re-verification of the (1,1) trial in rates.json.
Written by the referee; shares no code with rate_check.py / certify.py / edge.py.
Usage: python -I mycheck.py <rates.json> [u,v]
Only handles u=v=1 (one A panel, one B panel, two H panels)."""
import sys, json, time
from fractions import Fraction as Fr
from math import comb, factorial

path = sys.argv[1]
rows = json.loads(open(path, encoding='ascii').read())
t = [x for x in rows if (x['u'], x['v']) == (1, 1)][0]
S = t['den']
d = len(t['A'][0]) - 1
print('pair 1 1, degree', d, ', den =', S)
assert len(t['A']) == 1 and len(t['B']) == 1 and len(t['H']) == 2
assert all(type(z) is int for key in 'ABH' for q in t[key] for z in q)

# ---------- polynomial helpers (lists of Fractions / ints, low degree first)
def padd(p, q):
    n = max(len(p), len(q)); r = [0]*n
    for i, x in enumerate(p): r[i] += x
    for i, x in enumerate(q): r[i] += x
    return r
def pmul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q): r[i+j] += x*y
    return r
def pscale(p, c): return [x*c for x in p]
def peval(p, x):
    r = 0
    for c in reversed(p): r = r*x + c
    return r
def reflect(p):  # p(1-t)
    r = [0]*len(p)
    for i, c in enumerate(p):
        if c:
            for j in range(i+1): r[j] += c*comb(i, j)*(-1)**j
    return r
def cheb_to_mono(c):  # sum c_k T_k(2t-1) -> monomials (integers)
    T0, T1 = [1], [-1, 2]
    out = [0]
    for k, ck in enumerate(c):
        Tk = T0 if k == 0 else T1
        out = padd(out, pscale(Tk, ck))
        if k >= 1:
            T0, T1 = T1, padd(pmul([-2, 4], T1), pscale(T0, -1))
    return out
def mono_to_cheb(p):
    # x^n = 4^-n [ C(2n,n) + 2 sum_{k=1..n} C(2n,n-k) T_k(2x-1) ]
    out = [Fr(0)]*len(p)
    for n, c in enumerate(p):
        if c:
            w = Fr(c, 4**n)
            out[0] += w*comb(2*n, n)
            for k in range(1, n+1): out[k] += 2*w*comb(2*n, n-k)
    return out
def supbound(p):  # rigorous sup |p| on [0,1]: sum of |Chebyshev coefficients|
    return sum(abs(x) for x in mono_to_cheb(p))

# sanity: mono_to_cheb inverts cheb_to_mono
tst = [3, -1, 4, 1, -5, 9, 2, -6]
assert mono_to_cheb(cheb_to_mono(tst)) == tst

# ---------- the trial
cA, cB, cHm, cH0 = t['A'][0], t['B'][0], t['H'][0], t['H'][1]
A  = [Fr(x, S) for x in cheb_to_mono(cA)]
B  = [Fr(x, S) for x in cheb_to_mono(cB)]
Hm = [Fr(x, S) for x in cheb_to_mono(cHm)]   # H(-1+t)
H0 = [Fr(x, S) for x in cheb_to_mono(cH0)]   # H(t)
print('A == B as polynomials:', A == B, '; A symmetric under t->1-t:', A == reflect(A),
      '; H(-s)=H(s):', Hm == reflect(H0))
# endpoint / join conditions needed for the corner identity
assert peval(Hm, 0) == 1, 'H(-1) != 1'
assert peval(H0, 1) == 1, 'H(1) != 1'
assert peval(Hm, 1) == peval(H0, 0), 'H discontinuous at 0'
print('H(-1)=1, H(1)=1, H continuous at 0: exact')

def low(c):  # lower bound of sum c_k T_k on [-1,1]
    return Fr(c[0] - sum(abs(z) for z in c[1:]), S)
def high(c):
    return Fr(c[0] + sum(abs(z) for z in c[1:]), S)
def dbound(c):  # sup |d/dt| of sum c_k T_k(2t-1):  |T_k'|<=k^2, chain factor 2
    return Fr(2*sum(k*k*abs(z) for k, z in enumerate(c)), S)
aL, bL, hL = low(cA), low(cB), min(low(cHm), low(cH0))
assert aL > 0 and bL > 0 and hL > 0
KA, KB, KH = dbound(cA)/aL, dbound(cB)/bL, max(dbound(cHm), dbound(cH0))/hL
gL = aL*bL*hL
f = lambda x, n=12: format(float(x), '.%dg' % n)
print('lower bounds: A', f(aL), 'B', f(bL), 'H', f(hL), 'G', f(gL))
print('upper bounds: A', f(high(cA)), 'B', f(high(cB)), 'H', f(max(high(cHm), high(cH0))))
print('log-derivative bounds: K_A', f(KA), 'K_B', f(KB), 'K_H', f(KH))

# ---------- correlation [p,q](t) = int_0^{1-t} p(x) q(t+x) dx, direct O(d^3) formula
# int_0^{1-t} x^i (t+x)^j dx = sum_l C(i,l) (-t)^(i-l) (1 - t^(l+j+1))/(l+j+1)
def corr(p, q):
    out = [Fr(0)]*(len(p)+len(q))
    for i, pi in enumerate(p):
        if not pi: continue
        for j, qj in enumerate(q):
            if not qj: continue
            c = pi*qj
            for l in range(i+1):
                w = c*comb(i, l)*(-1)**(i-l)/Fr(l+j+1)
                out[i-l] += w
                out[i+j+1] -= w
    return out
# test corr on a small example against a hand integral: p=1,q=1 -> 1-t ; p=x,q=1 -> (1-t)^2/2
assert corr([Fr(1)], [Fr(1)]) == [1, -1]
assert corr([Fr(0), Fr(1)], [Fr(1)]) == [Fr(1, 2), -1, Fr(1, 2)]
# p=1, q=y -> int_0^{1-t} (t+x) dx = t(1-t) + (1-t)^2/2 = 1/2 - t^2/2
assert corr([Fr(1)], [Fr(0), Fr(1)]) == [Fr(1, 2), 0, Fr(-1, 2)]

t0 = time.time()
# Row at x=t:  R/A = int_0^t B(y) H(-1 + (1-t+y)) dy + int_t^1 B(y) H(y-t) dy
rowint = padd(reflect(corr(B, Hm)), corr(H0, B))
# Column at y=t: C/B = int_0^t A(x) H(t-x) dx + int_t^1 A(x) H(-1+(1+t-x)) dx
colint = padd(reflect(corr(A, reflect(H0))), corr(reflect(Hm), A))
# c(s)=int A(x)B(x+s)dx : s=t in [0,1] -> [A,B](t);  s=t-1 -> int_0^t A(1-t+z)B(z)dz=[B,A](1-t)
c0 = corr(A, B)
cm = reflect(corr(B, A))
print('correlations done in %.1fs' % (time.time()-t0))
row = pmul(A, rowint)
col = pmul(B, colint)
sm = pmul(Hm, padd([Fr(1)], cm))
s0 = pmul(H0, padd([Fr(1)], c0))
integ = lambda p: sum(Fr(c)/(i+1) for i, c in enumerate(p))
mR, mC, mS = integ(row), integ(col), integ(pmul(Hm, cm)) + integ(pmul(H0, c0))
print('int G three ways equal:', mR == mC == mS, ' int G - 1 =', f(mR-1, 6))
res = {}
for name, p in (('row', row), ('col', col), ('score[-1,0]', sm), ('score[0,1]', s0)):
    q = padd(p, [Fr(-1)])
    res[name] = supbound(q)
    print('sup|%s - 1| <= %s   (deg %d)' % (name, f(res[name], 20), len(q)-1))
eps = max(res.values())
u = v = 1
bfac = 1 + Fr(3, u)
assert 3*eps < gL and bfac*eps < hL, 'repair'
gap = (9/gL + (u+v)*bfac**2/hL)*eps**2
lin = (3 + (KA + KB + (u*u+v*v)*KH)/2)*eps
L = lin + gap
print('eps <=', f(eps, 20)); print('linear term', f(lin, 20), ' quadratic gap', f(gap, 20)); print('L <=', f(L, 20))
assert L < Fr(1, 4)
w = 1/(peval(A, 1)*peval(B, 1))
lo, hi = w*(1-2*L), w*(1+2*L)
def dec(x, places, up=False):
    n = x*10**places
    a = -((-n.numerator)//n.denominator) if up else n.numerator//n.denominator
    q, r = divmod(abs(a), 10**places)
    return ('-' if a < 0 else '') + str(q) + '.' + str(r).zfill(places)
print('w = 1/(A(1)B(1)) =', dec(w, 50))
print('exp(V) in [%s,\n           %s]' % (dec(lo, 44), dec(hi, 44, True)))
# also save float-evaluable data for the numeric cross-check
import pickle
pickle.dump(dict(cA=cA, cB=cB, cHm=cHm, cH0=cH0, S=S), open('trial11.pkl', 'wb'))
