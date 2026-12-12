"""Referee's independent double-precision solve of the (1,1) continuum problem.
Block coordinate descent on the convex dual D(A,B,H) from the start A=B=1,
Chebyshev collocation + split Gauss-Legendre quadrature.  No input trial is used.
Second part: evaluates D and the corner value for the stored rational trial."""
import numpy as np, sys, pickle
from numpy.polynomial.legendre import leggauss
from numpy.polynomial import chebyshev as Cb

def nodes(N):
    m = np.arange(N); th = np.pi*(2*m+1)/(2*N)
    return (1+np.cos(th))/2, (-1.0)**m*np.sin(th)
def interp_matrix(xn, wn, X):
    X = np.asarray(X, float).ravel()
    diff = X[:, None]-xn[None, :]
    hit = np.abs(diff) < 1e-15
    diff[hit] = 1.0
    M = wn[None, :]/diff
    M = M/M.sum(axis=1, keepdims=True)
    rows = hit.any(axis=1)
    M[rows] = hit[rows].astype(float)
    return M

def solve(N, Q, iters=6000, tol=1e-15, verbose=False):
    xn, wn = nodes(N)
    xi, om = leggauss(Q); xi = (xi+1)/2; om = om/2          # GL on [0,1]
    s = xn[:, None]; q = xi[None, :]
    # c_plus(s): A at (1-s)xi, B at (1-s)xi+s ; c_minus(s): A at s+(1-s)xi, B at (1-s)xi
    PA_p = interp_matrix(xn, wn, (1-s)*q).reshape(N, Q, N)
    PB_p = interp_matrix(xn, wn, (1-s)*q+s).reshape(N, Q, N)
    # row at x: first piece y=x*xi, H_minus at x(1-xi); second y=x+(1-x)xi, H_plus at (1-x)xi
    R_B1 = interp_matrix(xn, wn, s*q).reshape(N, Q, N)
    R_H1 = interp_matrix(xn, wn, s*(1-q)).reshape(N, Q, N)
    R_B2 = PB_p                     # x+(1-x)xi
    R_H2 = PA_p                     # (1-x)xi
    A = np.ones(N); B = np.ones(N)
    for it in range(iters):
        Aold, Bold = A.copy(), B.copy()
        # vacancy update
        cp = (1-xn)*np.einsum('q,mq,mq->m', om, PA_p@A, PB_p@B)
        cm = (1-xn)*np.einsum('q,mq,mq->m', om, PB_p@A, PA_p@B)
        Hp, Hm = 1/(1+cp), 1/(1+cm)
        # row update
        I = xn*np.einsum('q,mq,mq->m', om, R_B1@B, R_H1@Hm) + (1-xn)*np.einsum('q,mq,mq->m', om, R_B2@B, R_H2@Hp)
        A = 1/I
        # column update: first piece x=y*xi, H_plus at y(1-xi); second x=y+(1-y)xi, H_minus at (1-y)xi
        J = xn*np.einsum('q,mq,mq->m', om, R_B1@A, R_H1@Hp) + (1-xn)*np.einsum('q,mq,mq->m', om, R_B2@A, R_H2@Hm)
        B = 1/J
        g = np.sqrt(A.mean()/B.mean()); A, B = A/g, B*g      # gauge only
        ch = max(np.abs(A-Aold).max(), np.abs(B-Bold).max())
        if ch < tol: break
    cp = (1-xn)*np.einsum('q,mq,mq->m', om, PA_p@A, PB_p@B)
    cm = (1-xn)*np.einsum('q,mq,mq->m', om, PB_p@A, PA_p@B)
    Hp, Hm = 1/(1+cp), 1/(1+cm)
    # integrals by GL through interpolation
    E = interp_matrix(xn, wn, xi)
    I1 = lambda f: om@(E@f)
    intG = I1(Hp*cp)+I1(Hm*cm)
    D = -1 - om@np.log(E@A) - om@np.log(E@B) - om@np.log(E@Hp) - om@np.log(E@Hm) + intG + I1(Hp) + I1(Hm) - 2
    e1 = interp_matrix(xn, wn, [1.0]); e0 = interp_matrix(xn, wn, [0.0])
    corner = -np.log((e1@A)[0]*(e1@B)[0])
    info = dict(it=it, ch=ch, intG=intG, H0p=(e0@Hp)[0], H0m=(e0@Hm)[0], Hmin=min(Hp.min(), Hm.min()),
                A0=(e0@A)[0], A1=(e1@A)[0], B0=(e0@B)[0], B1=(e1@B)[0])
    return D, corner, info

np.set_printoptions(precision=16)
print('independent solve from A=B=1:')
print('  N   Q  iters   D (dual value)        exp(D)               exp(-log A(1)B(1))    int G     H(0)')
for N, Q in ((8, 24), (12, 32), (16, 40), (24, 56), (32, 72), (40, 90)):
    D, c, info = solve(N, Q)
    print('%3d %3d %5d  %.15f  %.15f  %.15f  %.12f  %.9f' % (N, Q, info['it'], D, np.exp(D), np.exp(c), info['intG'], info['H0p']))
print('  last: A(0),A(1),B(0),B(1) =', info['A0'], info['A1'], info['B0'], info['B1'], ' min H at nodes', info['Hmin'])

# ---- stored trial: dual value D by quadrature versus corner value w
tr = pickle.load(open('trial11.pkl', 'rb')); S = tr['S']
cf = lambda c: np.array([float(z)/float(S) for z in c])   # float(int)/float(int) fine at 1e-16
cA, cB, cHm, cH0 = map(cf, (tr['cA'], tr['cB'], tr['cHm'], tr['cH0']))
ev = lambda c, t: Cb.chebval(2*np.asarray(t)-1, c)
xi, om = leggauss(200); xi = (xi+1)/2; om = om/2
A_, B_ = lambda x: ev(cA, x), lambda y: ev(cB, y)
H_ = lambda sc: np.where(sc >= 0, ev(cH0, np.clip(sc, 0, 1)), ev(cHm, np.clip(sc+1, 0, 1)))
# int G as double integral split at y=x
intG = 0.0
for x, wx in zip(xi, om):
    y1 = x*xi; y2 = x+(1-x)*xi
    intG += wx*A_(x)*(x*(om@(B_(y1)*H_(y1-x))) + (1-x)*(om@(B_(y2)*H_(y2-x))))
D = -1 - om@np.log(A_(xi)) - om@np.log(B_(xi)) - om@np.log(ev(cHm, xi)) - om@np.log(ev(cH0, xi)) + intG + om@ev(cHm, xi) + om@ev(cH0, xi) - 2
w = 1/(A_(1.0)*B_(1.0))
print('\nstored rational trial (1,1): int G = %.15f' % intG)
print('  D by quadrature = %.15f   exp(D) = %.15f' % (D, np.exp(D)))
print('  corner: -log(A(1)B(1)) = %.15f   w = %.15f' % (np.log(w), w))
print('  H(0) = %.12f, min H on grid = %.12f, A(0)=%.12f A(1)=%.12f B(0)=%.12f B(1)=%.12f' % (ev(cH0, 0.0), min(ev(cH0, np.linspace(0,1,2001)).min(), ev(cHm, np.linspace(0,1,2001)).min()), A_(0.0), A_(1.0), B_(0.0), B_(1.0)))
tg = 1-ev(cH0, np.linspace(0, 1, 11))
print('  score density Tg = 1-H at s=0,0.1,..,1:', np.round(tg, 6))
