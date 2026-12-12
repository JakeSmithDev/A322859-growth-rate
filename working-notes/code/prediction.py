"""Holdout checks using the terms already known from the analysis.
Python standard library only. All predictions are empirical extrapolations.
"""
import argparse
import math
from decimal import Decimal as D,getcontext
from pathlib import Path

getcontext().prec=72
V=D('-0.2424664741216269144409429092432040892520708016915993186733515274608497')
C=D('1.58227309531885453656')
c=[D('-.182482171414975'),D('-.364200123050395')]
gap=D('.311462262980019024802')
def known(n,period):
    val=c[n%2]/n
    if period:val+=gap*[1,0,-1,0][n%4]/(2*n**3)
    return val
def observed(n,tab):return (D(tab[n])/math.factorial(n)/C).ln()-n*V

def train(tab,start,end,e,period=True):
    # Equal weights in n^2 times the log residual.
    nn=[n for n in range(start,end+1) if n%2==e]
    if len(nn)<2:raise ValueError('underspecified fit')
    X=[D(1)/n for n in nn]
    Y=[n*n*(observed(n,tab)-known(n,period)) for n in nn]
    x,y=sum(X)/len(X),sum(Y)/len(Y)
    slope=sum((a-x)*(b-y) for a,b in zip(X,Y))/sum((a-x)**2 for a in X)
    return y-slope*x,slope
def forecast(tab,start,end,n,period=True):
    a,b=train(tab,start,end,n%2,period)
    return known(n,period)+(a+b/n)/(n*n)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--counts',type=Path,default=Path('data/counts.txt'))
    p.add_argument('--end',type=int,default=34,help='training cutoff, inclusive')
    o=p.parse_args()
    tab=dict(tuple(map(int,row.split())) for row in o.counts.read_text(encoding='ascii').splitlines() if row.strip())
    end=o.end
    if end>max(tab):raise ValueError('insufficient data')
    print('log probability constant',V,'C',C)
    print('first order',*c,'even fourth-class gap',gap)
    print('n   observed log residual    n^2 after first order   also remove the cosine')
    for n in range(12,max(tab)+1):
        val=observed(n,tab)
        print(n,f'{val:.16f} {n*n*(val-known(n,False)):.14f} {n*n*(val-known(n,True)):.14f}')
    print('Comparison on four withheld sizes: maximum absolute relative error')
    print('first..last  parity-only fit   with fixed period-four term')
    for last in range(20,min(32,max(tab)-4)+1,2):
        for start in (12,16,20):
            if last-start<6:continue
            errors=[]
            for period in (False,True):
                errors.append(max(abs((forecast(tab,start,last,n,period)-observed(n,tab)).exp()-1)
                                  for n in range(last+1,last+5)))
            print(f'{start}..{last}',*(f'{z:.9E}' for z in errors))
    print('Prediction from the known four-class term with fit of a_e and b_e by parity.')
    for start in (12,16,20,22,24):
        if end-start<6:continue
        for e in (0,1):
            a,b=train(tab,start,end,e)
            print(f'{start}..{end}',('even','odd')[e],f'a={a:.10f} b={b:.10f}')
        print('n  Pn/rho^n  Pn/Pprev    signed relative error of scaled probability')
        for n in range(end+1,end+7):
            pred=forecast(tab,start,end,n)
            prev=observed(n-1,tab) if n==end+1 else forecast(tab,start,end,n-1)
            err=f'{(pred-observed(n,tab)).exp()-1:+.12E}' if n in tab else 'unobserved'
            print(n,f'{C*pred.exp():.14f} {(V+pred-prev).exp():.14f}',err)
if __name__=='__main__':main()
