"""Test period eight in the actual permutation integers.

Arithmetic checks use exact rational intervals for the logarithms. Forecasts
are formal extrapolations which set the unknown finite differences to zero.
"""
from fractions import Fraction as F
import argparse
from math import factorial
from pathlib import Path
from ratio_bounds import lin,log_p,recorded,rounded,exp_small,require
from certify import decimal

root=Path(__file__).resolve().parents[1]

def delta(shifts):
    weights=[1]
    for shift in shifts:
        weights=[a-b for a,b in zip(weights+[0]*shift,[0]*shift+weights)]
    return weights

def calculate(path,cut):
    # Centering constants, independently enclosed.
    C=recorded('fredholm-deep','C')
    logC=log_p(C[0])[0],log_p(C[1])[1]
    V=recorded('edge-check','log rho')
    c=[recorded('quadrature-check',s) for s in ('c_even','c_odd')]
    gap=recorded('marked-check','second difference')
    four=recorded('four-through34','Delta_4')
    a,b,u,v=[recorded('thirds',s) for s in
             ('cos(pi n/3)','sin(pi n/3)/sqrt(3)','cos(2pi n/3)','minus sin(2pi n/3)/sqrt(3)')]
    sizes=dict(tuple(map(int,line.split())) for line in path.read_text(encoding='ascii').splitlines() if line.strip())
    obs={n:log_p(F(z,factorial(n))) for n,z in sizes.items() if n}
    def wave(n):
        return lin((F([2,1,-1,-2,-1,1][n%6],2),a),(F([0,1,1,0,-1,-1][n%6],2),b),
                   (F([2,-1,-1][n%3],2),u),(F([0,-1,1][n%3],2),v))
    A=recorded('eighth','eighth cosine')
    B=recorded('eighth','eighth sine')
    def eighth(n):
        coeffs=[len(range(r,n,2))%4 for r in (0,1)]
        return lin((sum([1,0,-1,0][v] for v in coeffs),A),
                   (sum([0,1,0,-1][v] for v in coeffs),B))
    def center(n):
        return lin((n,V),(1,logC),(F(1,n),c[n%2]),(F((-1)**n,2*n*n),gap),
                   (F([1,0,-1,0][n%4],2*n**3),four),(F(1,n**5),wave(n)))
    def form(n,o):
        return lin((n**6,o),(-n**6,center(n)))
    weights=delta([1,2,4,4,12])
    def filt(n,x):
        return lin(*[(w,x(n-i)) for i,w in enumerate(weights) if w])
    def interval(x,d):
        return '['+decimal(x[0],d)+', '+decimal(x[1],d,True)+']'
    print('weights',*weights)
    print('n  filtered residual  filtered prediction  difference')
    for n in range(len(weights),max(obs)+1):
        val=filt(n,lambda j:form(j,obs[j]))
        target=filt(n,eighth)
        err=lin((1,val),(-1,target))
        print(n,interval(val,5),rounded(target,8),interval(err,5))
    require(len(weights)<=cut<=max(obs),'invalid cutoff')
    print('formal extrapolation from sizes through',cut,'by setting filtered error=0')
    print('n   predicted P_n/P_(n-1)   predicted P_n/rho^n  signed relative error in P_n')
    history={n:obs[n] for n in range(1,cut+1)}
    for n in range(cut+1,cut+7):
        value=lin((1,filt(n,eighth)),*[(-w,form(n-i,history[n-i])) for i,w in enumerate(weights) if i and w])
        history[n]=lin((1,center(n)),(F(1,n**6),value))
        ratio=exp_small(lin((1,history[n]),(-1,history[n-1])))
        scaled=exp_small(lin((1,history[n]),(-n,V)))
        err='unobserved' if n not in obs else interval(lin((1,exp_small(lin((1,history[n]),(-1,obs[n])))),(-1,(1,1))),14)
        print(n,interval(ratio,14),interval(scaled,14),err)
    print('All displayed intervals describe the computations only.')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--counts',type=Path,default=root/'data/counts.txt')
    p.add_argument('--cut',type=int,default=36)
    o=p.parse_args()
    calculate(o.counts,o.cut)
