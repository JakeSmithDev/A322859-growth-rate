"""Extrapolate the real contractions and compare to the exact counts if supplied.
Run this file before passing --counts to reproduce the independent predictions.
Here extrapolation is only a numerical sensitivity check.
"""
import argparse
import math
import numpy as np
from pathlib import Path
from correction import endpoints
from loops import V

LOGC=math.log(1.58227309531885453654)

def fitted(vals,degree):
    n,g=np.asarray(vals).T
    return np.polynomial.polynomial.polyfit((256/n)**2,g,degree)[0]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--counts',type=Path)
    p.add_argument('--coeff',type=Path,default=Path('data/correction.txt'))
    o=p.parse_args()
    vals=[]
    for row in o.coeff.read_text(encoding='ascii').splitlines():
        r=row.split()
        if r and r[0].isdecimal():vals.append((int(r[0]),float(r[-3])))
    print('min even n  power in n^-2  odd gamma  even gamma')
    for t in (64,128,192,256):
        for d in (1,2,3):
            estimates=[fitted([(n,y) for n,y in vals if n%2==b and n>=t-b],d) for b in (1,0)]
            print(t,d,' '.join('%.12f'%x for x in estimates))
    _,even,odd=endpoints()
    gamma=sum(estimates)/2
    cc=[even+gamma,odd+gamma]
    print('extrapolation, heuristic: gamma and two log coefficients')
    print(' '.join('%.12f'%x for x in (gamma,*cc)))
    print('First-order predictions ignoring order n^-2 and smaller terms')
    print('n  scaled  ratio_to_previous')
    def pred(n):return LOGC+cc[n%2]/n
    for n in range(31,41):
        print(n,'%.12f'%math.exp(pred(n)),'%.12f'%math.exp(V+pred(n)-pred(n-1)))
    if o.counts:
        tab=dict(tuple(map(int,line.split())) for line in o.counts.read_text().splitlines() if line.strip())
        print('n n*log(Pn/(C*rho^n)) predicted c_e n^2*log(obs/pred) signed_scaled_ratio')
        for n in range(12,max(tab)+1):
            obs=math.log(tab[n]/math.factorial(n))-V*n
            q=tab[n]/tab[n-1]/n/math.exp(V)
            print(n,' '.join('%.11f'%v for v in (n*(obs-LOGC),cc[n%2],
                                               n*n*(obs-pred(n)),(-1)**n*n*(q-1))))
if __name__=='__main__':main()
