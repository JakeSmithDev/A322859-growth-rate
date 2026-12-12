"""Dual Galerkin solve for A322859, using only NumPy.

Run  python code/spectral.py  from the project root.
Use --export path.json to generate an optional integer polynomial witness.
There is no input file. Each optimization starts at zero.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import argparse
import json
import numpy as np
from numpy.polynomial.legendre import legvander, leggauss
from numpy.polynomial import Chebyshev

def design(x, z, degree):
    # row log weight has mean zero and is reflection symmetric.
    # The two unit panels of z=2y use reflected copies of the column log weight.
    a = legvander(2*x-1, degree)[..., 2::2]
    b = legvander(2*np.minimum(z, 2-z)-1, degree)
    return np.concatenate((a, b), axis=-1)

def quadrature(d, order):
    # Integrate first along a score line z-x=s and then over s.
    v, w = leggauss(order)
    t, w = (v+1)/2, w/2
    t = t[:,None]
    x0, x1 = (1-t)*t.T, (1-t) + t*t.T
    X = np.concatenate((x1, np.hstack((x0,x1)), x0), axis=1)
    Z = X + np.repeat(np.hstack((t-1,t,t+1)),[order,2*order,order],axis=1)
    W0, W1 = (1-t)*w/2, t*w/2
    W = np.hstack((W1,W0,W1,W0))
    D = design(X, Z, d)
    return [(w, W[:,i*order:j*order], D[:,i*order:j*order,:])
            for i,j in [(0,1),(1,3),(3,4)]]

def derivatives(coeff, panels, d):
    # D = -1 - b0 + integral log(1 + c).
    val = -1.0 - coeff[d//2]
    grad = np.zeros_like(coeff)
    grad[d//2] = -1.0
    hess = np.zeros((len(coeff),len(coeff)))
    for w, W, X in panels:
        V = W * np.exp(X @ coeff)
        c = V.sum(axis=1)
        val += w @ np.log1p(c)
        p = V / (1+c[:,None])
        u = np.einsum('ij,ijk->ik',p,X)
        grad += w @ u
        A = X.reshape(-1, len(coeff))
        hess += A.T @ (A * (w[:,None]*p).reshape(-1,1)) - u.T @ (w[:,None]*u)
    return val, grad, hess

def solve(d, order):
    X = quadrature(d,order)
    coeff = np.zeros(d//2+d+1)
    for k in range(20):
        val, grad, hess = derivatives(coeff, X, d)
        if np.max(np.abs(grad)) < 2e-14:
            return coeff, val, np.max(np.abs(grad)), k
        coeff -= np.linalg.solve(hess, grad)
    raise ArithmeticError("Newton solve did not converge")

def weights(d, a):
    def A(x):
        return np.exp(legvander(2*x-1,d)[...,2::2] @ a[:d//2])
    def B(z):
        return np.exp(legvander(2*np.minimum(z,2-z)-1,d) @ a[d//2:])
    v, w = leggauss(64)
    def H(s):
        # split where z hits 1, clipping to the board
        s = np.asarray(s)[...,None]
        lo, hi = np.maximum(-s,0.), np.minimum(2-s,1.)
        mid = np.clip(1-s,lo,hi)
        def seg(l,r):
            x = (l+r)/2 + (r-l)*v/2
            return ((r-l)/4 * A(x)*B(s+x)) @ w
        return 1/(1+seg(lo,mid)+seg(mid,hi))
    return A,B,H

def export(d, a, deg, filename):
    A,B,H = weights(d,a)
    # Shifted Chebyshev basis T_j(2t-1). This is only a proposal.
    # The standalone exact verifier never needs the floating-point solve.
    def packed(fun, even=False):
        coeff = Chebyshev.interpolate(lambda v:fun((v+1)/2), deg).coef
        return [0 if even and k%2 else int(round(q*10**17))
                for k,q in enumerate(coeff)]
    out = dict(den=10**17, A=packed(A,True), B=packed(B),
               L=packed(lambda t:H(t-1)), M=packed(H,True))
    with open(filename, 'w', encoding='ascii') as f:
        json.dump(out,f,indent=2)
        f.write("\n")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--export")
    ap.add_argument("--degree", type=int, default=18)
    args = ap.parse_args()
    print(" d   q iterations  max_abs_grad       dual_value          exp(dual_value)")
    for d,q in [(0,16),(1,16),(2,16),(3,16),(4,20),(6,24),(8,32),(10,40),
                (12,48),(16,64),(20,80)]:
        coeff, val, err, steps = solve(d,q)
        print(f"{d:2d} {q:3d}     {steps:2d}        {err:.2e}    {val: .15f}   {np.exp(val):.15f}")
    A,B,H=weights(d,coeff)
    s = np.linspace(-1,2,3001)
    h = H(s)
    x = np.linspace(0,1,1001)
    z = np.linspace(0,2,2001)
    G = A(x)[:,None]*B(z)*h[np.arange(2001)[None,:]+1000-np.arange(1001)[:,None]]
    print("sampled max f = %.12f at s = %.6f" % (1-h.min(),s[h.argmin()]))
    print("sampled range g = [%.12f, %.12f]" % (G.min(),G.max()))
    if args.export:
        export(d,coeff,args.degree,args.export)

if __name__=="__main__":
    main()
