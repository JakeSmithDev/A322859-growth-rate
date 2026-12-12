"""Exact interval tests of the two ratio coefficients and count-only brackets.

Only count-derived quantities enter the two proposed endpoints. The rate
certificate is used separately to check their sides. Standard library only.
"""
from fractions import Fraction as F
from math import comb,factorial,floor,ceil
import argparse
from pathlib import Path
from edge import log_near_one
from certify import decimal,require,show

ROOT=Path(__file__).resolve().parents[1]
def recorded(name,prefix):
    lines=(ROOT/'data'/(name+'.txt')).read_text(encoding='ascii').splitlines()
    row,=[s for s in lines if s.startswith(prefix+' [')]
    return tuple(map(F,row.split('[')[1].split(']')[0].split(', ')))
def lin(*terms):
    a=b=F(0)
    for factor,(lo,hi) in terms:
        require(lo<=hi,'interval')
        u,v=factor*lo,factor*hi
        a+=min(u,v)
        b+=max(u,v)
    return a,b
def enclose(l,r,places=43):
    s=10**places
    return F(floor(l*s),s),F(ceil(r*s),s)
def rounded(x,k):
    x0,x1=map(lambda v:round(v,k),x)
    require(x0==x1,'ambiguous rounding')
    return decimal(x0,k)
def positive(x):
    if x[0]>0:return True
    if x[1]<0:return False
    if x[0]==x[1]==0:raise ArithmeticError('exact tie')
    raise ArithmeticError('insufficient precision')
def exp_small(x):
    # -1 < x < 1, through degree 56, both endpoint tails.
    def approx(y):
        require(abs(y)<1,'exponential range')
        return sum(y**j/factorial(j) for j in range(57))
    err=F(2,factorial(57))
    return approx(x[0])-err,approx(x[1])+err
def log_p(x):
    count=0
    while x<F(4,5):
        x*=2
        count+=1
    log2=lin((1,log_near_one(F(4,3),45)),(1,log_near_one(F(3,2),45)))
    return enclose(*lin((1,log_near_one(x,45)),(-count,log2)))
def coefficients():
    diff=recorded('marked-check','second difference')
    c={e:recorded('quadrature-check',v) for e,v in [(1,'c_even'),(-1,'c_odd')]}
    gap=recorded('parity-check','Delta')
    four=recorded('four-check','Delta_4') if (ROOT/'data/four-check.txt').exists() else recorded('four-through34','Delta_4')
    for e in [1,-1]:
        d=lin((e,diff),(-1,c[-e]))
        k=lin((1,d),(F(1,2),tuple(v*v for v in gap)))
        print('sign',e)
        show('d',d,14)
        show('k',k,14)
        for line,p in [('log',d),('relative',k)]:
            margin=lin((2,p),(-1,four))
            show(line+' margin',margin,14)
            require(positive(margin),'asymptotic sign')
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--counts',type=Path,default=ROOT/'data/counts.txt')
    args=p.parse_args()
    counts=dict(tuple(map(int,s.split())) for s in args.counts.read_text(encoding='ascii').splitlines() if s.strip())
    N=max(counts)
    tab={n:log_p(F(counts[n],factorial(n))) for n in range(N+1)}
    V=recorded('edge-check','log rho')
    lo,hi=recorded('edge-check','rho')
    rho_inv=(1/hi,1/lo)
    gap=recorded('parity-check','Delta')
    coefficients()
    print('Checking signs at every available n. Each list records indices failing the stated eventual comparison.')
    ratio={n:F(counts[n],n*counts[n-1]) for n in range(1,N+1)}
    logratio={n:lin((1,tab[n]),(-1,tab[n-1])) for n in ratio}
    rel={n:lin((n*x,rho_inv),(-n,(F(1),F(1)))) for n,x in ratio.items()}
    logs={n:lin((n,x),(-n,V)) for n,x in logratio.items()}
    for name,d in [('relative',rel),('log',logs)]:
        print(name,'ratio alternating with correct sign fails', [n for n in d if not positive(lin(((-1)**n,d[n])))])
        print(name,'exceeds signed leading term fails', [n for n in d if not positive(lin((1,d[n]),(-(-1)**n,gap)))])
        print(name,'scaled difference at n smaller than at n-2 fails', [n for n in d if n>=3 and not positive(lin((1,d[n-2]),(-1,d[n])))])
    print('raw ratio at n closer in parity direction than at n-2 fails',
          [n for n in ratio if n>=3 and (-1)**n*(ratio[n-2]-ratio[n])<=0])
    print('same-parity growth at n fails',[n for n in ratio if n>=2 and not positive(lin((1,tab[n]),(-1,tab[n-2]),(-2,V)))])
    print('n ratio n*relative n*log second residual in log')
    for n in range(4,N+1):
        print(n,rounded((ratio[n],ratio[n]),13),rounded(rel[n],13),rounded(logs[n],13),
              rounded(lin((n,logs[n]),(-n*(-1)**n,gap)),9))
    print('h k estimate V estimate rho 3 h^4 times (estimate - V) sign_matches')
    values={}
    for h in range(2,(N-2)//4+1,4):
        for k in range(2,N-4*h+1,2):
            y=lin(*[(F((-1)**j*comb(4,j)*(k+j*h)**3,24*h**4),tab[k+j*h]) for j in range(5)])
            values[k,h]=y
            diff=lin((3*h**4,y),(-3*h**4,V))
            print(h,k,rounded(y,15),rounded(exp_small(y),15),rounded(diff,12),
                  positive(lin(((-1)**(k//2),diff))))
    print('h k exponential of average of log estimates at k,k+2')
    for k,h in values:
        if (k+2,h) in values:
            y=lin((F(1,2),values[k,h]),(F(1,2),values[k+2,h]))
            print(h,k,rounded(exp_small(y),15))
if __name__=='__main__':main()
