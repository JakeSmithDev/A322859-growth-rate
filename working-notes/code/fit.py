"""Parity and finite-size fits for A322859. Run from the project root.
No random error model is assumed. Read differences of fits as sensitivity.
"""
from pathlib import Path
import argparse
import math
import numpy as np

LOG_RHO=-0.2424664741216269144409429092432040892521

def log_scaled(n,x):
    return math.log(x/math.factorial(n))-n*LOG_RHO

def design(n,model):
    t=n.astype(float)
    b=(-1.)**n
    u=20/t
    # Columns in ordinary, unscaled log n. Other columns are scaled
    # by 20 so the inverse powers are of comparable size.
    cols=[np.ones_like(t)]
    if model in ('two','two+1','two+2'):
        cols.append(b)
    if not model.startswith('fixed'):
        cols.append(np.log(t))
    if model!='two':
        cols.extend([u,b*u])
    if model.endswith('2') or model.endswith('4'):
        cols.extend([u*u,b*u*u])
    if model.endswith('4'):
        cols.extend([np.cos(np.pi*(n%4)/2)*u*u,np.sin(np.pi*(n%4)/2)*u*u])
    return np.column_stack(cols)

def fit(tab,start,end,model):
    n=np.arange(start,end+1)
    y=np.array([log_scaled(int(j),tab[int(j)]) for j in n])
    X=design(n,model)
    a,_,rank,_=np.linalg.lstsq(X,y,rcond=None)
    if rank!=X.shape[1]:
        raise ArithmeticError("deficient design")
    rms=math.sqrt(np.mean((X@a-y)**2))
    pair=model.startswith('two')
    common=a[0]
    split=a[1] if pair else 0.
    beta=0. if model.startswith('fixed') else a[1+int(pair)]
    return beta,math.exp(common+split),math.exp(common-split),rms,a

def main():
    p=argparse.ArgumentParser()
    p.add_argument('file',type=Path,nargs='?',default=Path('data/counts.txt'))
    args=p.parse_args()
    tab=dict(tuple(map(int,s.split())) for s in args.file.read_text(encoding='ascii').splitlines() if s.strip())
    N=max(tab)
    print("n  a(n)  Pn/rho^n  (P_n/P_(n-1))  raw_pair_beta")
    for n in range(6,N+1):
        y=log_scaled(n,tab[n])
        beta=(y-log_scaled(n-2,tab[n-2]))/math.log(n/(n-2))
        print(f"{n:2} {tab[n]} {math.exp(y):.12f} {tab[n]/tab[n-1]/n:.12f} {beta:+.9f}")
    models=['two','two+1','two+2','one+1','one+2','one+4','fixed+2','fixed+4']
    print("fit(first..last) model beta C_even C_odd rms_log")
    for start in [12,16,20]:
        for m in models:
            beta,even,odd,rms,a=fit(tab,start,N,m)
            print(f"{start}..{N} {m:8s} {beta:+.9f} {even:.10f} {odd:.10f} {rms:.3e}")
    print("out-of-sample: fit 12..cutoff, test next 4. max relative error")
    for end in (20,24,26,28,30,32):
        if end+4>N: continue
        nn=np.arange(end+1,end+5)
        real=np.array([log_scaled(int(j),tab[int(j)]) for j in nn])
        for m in models:
            beta,even,odd,rms,a=fit(tab,12,end,m)
            err=np.max(np.abs(np.expm1(design(nn,m)@a-real)))
            print(f"{end} {m:8s} {err:.8e}")
    for end in sorted({30,N}):
        if end>N: continue
        nn=np.arange(end+1,end+5)
        print(f"Fit 12..{end}. Predictions of P_n/rho^n for n={end+1}..{end+4}.")
        for m in models:
            a=fit(tab,12,end,m)[-1]
            print(f"{m:8s}",' '.join(f"{z:.10f}" for z in np.exp(design(nn,m)@a)))
    print("fixed+4 regression, with common constant and beta fixed at zero:")
    a=fit(tab,16,N,'fixed+4')[-1]
    print("C = %.12f" % math.exp(a[0]))
    print("coefficients of 1/n in log, even and odd: %.10f %.10f" % (20*(a[1]+a[2]),20*(a[1]-a[2])))
    print("coefficients of 1/n^2 in log, n mod 4 = 0 to 3:",' '.join(
          "%.10f"%(400*(a[3]+(-1)**j*a[4]+[a[5],a[6],-a[5],-a[6]][j])) for j in range(4)))

if __name__=="__main__": main()
