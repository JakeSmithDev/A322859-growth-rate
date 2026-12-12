"""Short finite-difference estimates of log rho and rho from exact counts.

Only the side comparisons use the independently certified constants.
All intervals here are rational. See Section 35.20 of the study.
"""
from fractions import Fraction as F
from math import factorial,prod,gcd
from pathlib import Path
import argparse
from ratio_bounds import lin,log_p,recorded,positive,exp_small,rounded,require
from eighth_counts import delta

ROOT=Path(__file__).resolve().parents[1]
SHIFTS={1:(1,1),3:(1,2,2,2),5:(1,2,2,4,4,4),6:(1,4,4,4,4,6,6)}
PERIOD={1:2,3:4,5:6,6:8}
MINDEG={1:2,3:7,5:17,6:29}

def phases():
    for s in SHIFTS:
        p=PERIOD[s]
        if s==1:
            amplitudes=[recorded('parity-check','Delta')]
            yield s,amplitudes,[(F((-1)**n,2),) for n in range(p)]
        if s==3:
            amplitudes=[recorded('four-through34','Delta_4')]
            yield s,amplitudes,[(F(x,2),) for x in (1,0,-1,0)]
        if s==5:
            amplitudes=[recorded('thirds',x) for x in
                ('cos(pi n/3)','sin(pi n/3)/sqrt(3)','cos(2pi n/3)','minus sin(2pi n/3)/sqrt(3)')]
            yield s,amplitudes,[tuple(F(x,2) for x in row) for row in
                zip([2,1,-1,-2,-1,1],[0,1,1,0,-1,-1],[2,-1,-1]*2,[0,-1,1]*2)]
        if s==6:
            amplitudes=[recorded('eighth',x) for x in ('eighth cosine','eighth sine')]
            yield s,amplitudes,[(2,0),(1,1),(0,2),(-1,1),(-2,0),(-1,-1),(0,-2),(1,-1)]

def weights(s):
    # product (x^d-1), ascending coefficients
    return delta(SHIFTS[s])[::-1]

def check_moments(s,w):
    require(len(w)-1==MINDEG[s],'span')
    require(sum(a*i**(s+1) for i,a in enumerate(w))==factorial(s+1)*prod(SHIFTS[s]),'scale')
    for period,degree in [(1,s),(2,s-1 if s>=3 else -1),(4,s-3 if s>=5 else -1),
                          (6,s-5 if s>=6 else -1)]:
        for j in range(degree+1):
            for r in range(period):
                require(sum(a*i**j for i,a in enumerate(w) if i%period==r)==0,'periodic moment')

def response(s,amplitudes,rows,h,w):
    p=len(rows)
    def v(n,d):return rows[n%p][d]
    def simple(n,d):
        if s==1:return 4*v(n,d)
        if s==3:return 8*(v(n,d)-v(n+h,d))
        if s==5:return 9*(v(n+5*h,d)-v(n+4*h,d)-v(n+h,d)+v(n,d))
        return -32*(v(n+7*h,d)-v(n+6*h,d))
    output=[]
    for n in range(p):
        a=[sum(z*v(n+i*h,d) for i,z in enumerate(w)) for d in range(len(amplitudes))]
        require(a==[simple(n,d) for d in range(len(amplitudes))],'phase formula')
        output.append(lin(*zip(a,amplitudes)))
    for d in range(len(amplitudes)):
        require(sum(simple(n,d) for n in range(p))==0,'mean phase')
    return output

def admissible(h,s):
    return gcd(h,PERIOD[s])==1

def run(path):
    counts=dict(tuple(map(int,s.split())) for s in path.read_text(encoding='ascii').splitlines() if s.strip())
    N=max(counts)
    logs={n:log_p(F(counts[n],factorial(n))) for n in range(N+1)}
    V=recorded('edge-check','log rho')
    for s,amplitudes,rows in phases():
        weights_s=weights(s)
        check_moments(s,weights_s)
        span=len(weights_s)-1
        p=len(rows)
        factor=factorial(s+1)*prod(SHIFTS[s])
        print('order',s,'scale',factor,'span',span,'weights',*weights_s)
        for h in range(1,p):
            if not admissible(h,s):continue
            a=response(s,amplitudes,rows,h,weights_s)
            sides=''.join('+' if positive(t) else '-' for t in a)
            require('+' in sides and '-' in sides,'both signs')
            print('h mod',p,'=',h,'sides',sides,'limiting scaled errors',*[rounded(t,9) for t in a])
        print('h k end estimate_log_rho estimate_rho scaled_error limit sign_match')
        for h in range(1,N//span+1):
            if not admissible(h,s):continue
            a=response(s,amplitudes,rows,h,weights_s)
            bad=[]
            numer=factor*h**(s+1)
            seen=[]
            for k in range(N-h*span+1):
                terms=[(z*(k+i*h)**s,logs[k+i*h]) for i,z in enumerate(weights_s) if z]
                x=lin(*terms)
                y=lin((F(1,numer),x))
                error=lin((1,x),(-numer,V))
                predicted=a[k%p]
                ok=positive(error)==positive(predicted)
                if not ok:bad.append(k)
                seen.append(y)
                print(h,k,k+h*span,rounded(y,15),rounded(exp_small(y),15),rounded(error,9),
                      rounded(predicted,9),ok)
            print('order',s,'step',h,'failed starts',bad,'of',len(seen))
            lag=p//2
            group=p if s==5 else lag+1
            if len(seen)>=group:
                t=seen[-group:] if s==5 else [seen[-group],seen[-1]]
                m=lin(*[(F(1,len(t)),y) for y in t])
                print('last phase-canceling geometric mean',rounded(exp_small(m),15))
    print('All periodic moments, shortcut identities and arithmetic checks passed.')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--counts',type=Path,default=ROOT/'data/counts.txt')
    run(ap.parse_args().counts)
