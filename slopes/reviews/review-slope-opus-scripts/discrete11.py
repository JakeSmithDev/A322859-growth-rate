"""Independent numerical value of V_{1,1}: discretise the continuum problem on an
N x N midpoint grid (labels k=j-i, trapezoid in s), solve the discrete dual by
exact block-coordinate minimisation (A,B,H updates), report dual value, primal
value at the induced feasible density, and Richardson extrapolation in 1/N^2.
"""
import numpy as np, sys, math

def solve(N, tol=1e-15, maxit=200000):
    A = np.ones(N); B = np.ones(N)
    def corrAB(A, B):
        # c_k = (1/N) sum_i A_i B_{i+k}, k=-(N-1)..N-1 -> index k+N-1
        return np.correlate(B, A, mode='full') / N
    c = corrAB(A, B); H = 1 / (1 + c)
    last = None
    for it in range(maxit):
        # A_i = 1 / ((1/N) sum_j B_j H_{j-i})
        # sum_j B_j H_{j-i}: H index (j-i)+N-1
        rowsum = np.correlate(H, B, mode='valid')  # length N: for shift
        # np.correlate(H,B,'valid')[m] = sum_j H[m+j] B[j]; need j-i+N-1 = m+j => m=N-1-i
        A = 1 / (rowsum[::-1] / N)
        colsum = np.convolve(A, H, mode='full')    # sum_i A_i H[j-i+N-1]
        B = 1 / (colsum[N - 1:2 * N - 1] / N)
        c = corrAB(A, B); H = 1 / (1 + c)
        if it % 50 == 0:
            Dval = -1 - np.mean(np.log(A)) - np.mean(np.log(B)) + np.sum(np.log1p(c)) / N
            if last is not None and abs(Dval - last) < tol: break
            last = Dval
    # residuals
    G = A[:, None] * B[None, :] * H[(np.arange(N)[None, :] - np.arange(N)[:, None]) + N - 1]
    R = G.sum(1) / N; C = G.sum(0) / N
    occ = np.array([np.trace(G, offset=k) for k in range(-(N - 1), N)]) / N  # T G at s=k/N
    Dval = -1 - np.mean(np.log(A)) - np.mean(np.log(B)) + np.sum(np.log1p(c)) / N
    # primal value of the discrete functional at g=G (marginals ~1): -mean(G log G) - 1 - (1/N) sum phi(1-occ)
    h = 1 - occ
    prim = -np.mean(G * np.log(G)) - 1 - np.sum(h * np.log(h)) / N
    corner = -math.log(A[-1] * B[-1])
    return dict(N=N, it=it, D=Dval, primal=prim, res=max(abs(R - 1).max(), abs(C - 1).max(), abs(occ + H - 1).max()),
                Hmin=H.min(), corner=corner)

if __name__ == '__main__':
    Ns = [int(x) for x in sys.argv[1:]] or [50, 100, 200, 400, 800]
    out = []
    for N in Ns:
        r = solve(N)
        out.append(r)
        print('N=%5d it=%6d D=%.15f primal=%.15f res=%.1e Hmin=%.6f exp(D)=%.12f' % (N, r['it'], r['D'], r['primal'], r['res'], r['Hmin'], math.exp(r['D'])), flush=True)
    # Richardson in h=1/N^2 (and 1/N^4)
    V = [r['D'] for r in out]
    print('Richardson (assume V_N = V + a/N^2 + b/N^4 + ...):')
    for i in range(1, len(Ns)):
        r1 = (Ns[i] ** 2 * V[i] - Ns[i - 1] ** 2 * V[i - 1]) / (Ns[i] ** 2 - Ns[i - 1] ** 2)
        print('  N=%d,%d: V~%.13f exp=%.13f' % (Ns[i - 1], Ns[i], r1, math.exp(r1)))
    if len(Ns) >= 3:
        for i in range(2, len(Ns)):
            n0, n1, n2 = Ns[i - 2], Ns[i - 1], Ns[i]
            M = np.array([[1, n ** -2, n ** -4] for n in (n0, n1, n2)])
            sol = np.linalg.solve(M, np.array(V[i - 2:i + 1]))
            print('  3-pt N=%d..%d: V~%.14f exp=%.14f' % (n0, n2, sol[0], math.exp(sol[0])))
