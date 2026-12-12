"""Sensitivity of the joint growth and power estimates, Section 12.
All fits here allow beta to vary. No error model or confidence intervals.
"""
from decimal import Decimal as D, localcontext
from pathlib import Path
import argparse
from math import factorial
from prediction import V,c,gap

G2=D('0.00126947532411')
MODELS=['raw','smooth','phase','calibrated']

def normal(rows):
    # Solve the normal equations for rows (x, y), using extra precision.
    m=len(rows[0][0])
    A=[[sum(x[j]*(x[k] if k<m else y) for x,y in rows)
                  for k in range(m+1)] for j in range(m)]
    for j in range(m):
        i=max(range(j,m),key=lambda i:abs(A[i][j]))
        A[j],A[i]=A[i],A[j]
        if not A[j][j]:raise ArithmeticError('rank')
        A[j]=[v/A[j][j] for v in A[j]]
        for i in range(m):
            if i!=j:
                A[i]=[u-A[i][j]*v for u,v in zip(A[i],A[j])]
    return [row[-1] for row in A]

def fit(counts,start,end,model,estimate,prec):
    with localcontext() as ctx:
        ctx.prec=prec
        def design(n):
            t=D(n)
            e=D((-1)**n)
            x=[D(1),t.ln()]
            q=D(0) if estimate else V*t
            if estimate:x.append(t)
            w=D([1,0,-1,0][n%4])
            if model=='raw':x.append(e)
            if model in ('smooth','phase'):
                x.extend([1/t,e/t,1/t**2,e/t**2])
                if model=='phase':x.extend([1/t**3,e/t**3,w/t**3])
            if model=='calibrated':
                q+=c[n%2]/t+(e*G2/2)/t**2+(w*gap/2)/t**3
                x.extend([1/t**2,1/t**3,e/t**3])
            return x,q
        def ob(n):return (D(counts[n])/factorial(n)).ln()
        rows=[]
        for n in range(start,end+1):
            x,q=design(n)
            rows.append((x,ob(n)-q))
        b=normal(rows)
        def resid(n):
            x,q=design(n)
            return q+sum(t*w for t,w in zip(x,b))-ob(n)
        err=(sum(resid(n)**2 for n in range(start,end+1))/len(rows)).sqrt()
        out=max((abs(resid(n).exp()-1) for n in range(end+1,max(counts)+1)),default=None)
        rho=b[2].exp() if estimate else V.exp()
        split=b[-1] if model=='raw' else D(0)
        return [rho,b[1],(b[0]+split).exp(),(b[0]-split).exp(),err,out]

def summary(values):
    a,b,d,e,f,g=values
    return f'{a:.12f} {b:+.10f} {d:.10f} {e:.10f} {f:.6E} '+('-' if g is None else f'{g:.6E}')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--counts',type=Path,default=Path(__file__).resolve().parents[1]/'data/counts.txt')
    opt=ap.parse_args()
    counts=dict(tuple(map(int,l.split())) for l in opt.counts.read_text(encoding='ascii').splitlines() if l.strip())
    print('sample model rate rho beta C_even C_odd rms_log max_relative_error_after_sample')
    for end in [30,max(counts)]:
        for start in [12,16,20,24]:
            # Retain at least four degrees of freedom in the largest design.
            if end-start+1<14:continue
            for model in MODELS:
                for estimate in [False,True]:
                    def go(prec):return summary(fit(counts,start,end,model,estimate,prec))
                    s=go(78)
                    if go(108)!=s:raise ArithmeticError('precision check')
                    print(f'{start}..{end} {model:10s} '+('free ' if estimate else 'fixed'),s)
    print('Displayed fit entries agree at precisions 78 and 108.')
