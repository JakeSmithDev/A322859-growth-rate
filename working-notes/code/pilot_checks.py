"""Reproduce rejected shortcuts and normalization errors discussed in Appendix D."""
import argparse
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
import json
from pathlib import Path
from certify import cheb,show,require,decimal
from edge import verify
DATA=Path(__file__).resolve().parents[1]/'data'

def polynomial_checks():
    raw=json.loads((DATA/'refined.json').read_text(encoding='ascii'))
    L,M=[cheb(raw[key],raw['den']) for key in 'LM']
    def value(p,x):return sum(a*x**k for k,a in enumerate(p))
    h=Q(1,10)
    left,mid,right=[value(L,j*h) for j in range(3)]
    w=value(M,Q(2,5))
    err=Q(2,10**21)
    for label,w0 in [('L(0)',left),('L(1/10)',mid),('L(1/5)',right),('M(2/5)',w)]:
        show(label+' with allowance',(w0-err,w0+err),20)
    gap=(mid-err)**2-(left+err)*(right+err)
    print('log-convexity violation at least',decimal(gap,20))
    require(gap>0,'left panel test')
    require(w+err<Q(5209,10000),'middle panel test')
    with redirect_stdout(StringIO()):
        lo,hi,a,b=verify(DATA/'edge144.json',110)
    for label,x,y in [('rho',lo,hi),('log rho',a,b)]:
        print('degree 144',label,'agrees after rounding to 110, 120',round(x,110)==round(y,110),
              round(x,120)==round(y,120))

def gauge_checks(digits):
    from precision import propose
    raw=json.loads((DATA/'refined.json').read_text(encoding='ascii'))
    for gauge in (False,True):
        print('degree 52 digits',digits,'gauge',gauge)
        try:propose(52,digits,raw,gauge=gauge,limit=240)
        except ArithmeticError as e:
            if str(e)!='trial failed to stabilize':raise
            print('did not stabilize in 240 cycles')

def normalization_checks():
    import numpy as np
    from quadrature_grid import finite,reference
    from quadrature_run import values
    from spectral import solve,weights
    from loops import shape
    n=8
    A,B,_=weights(16,solve(16,48)[0])
    exact,test=finite(n)
    _,_,p,E=shape(n,A,B,details=True)
    i,j=np.indices(p.shape)
    s=n+2*j-i
    z=np.r_[np.ones(n),-np.ones(n)]/(2*n)**.5
    K=np.block([[np.eye(n),p],[p.T,np.eye(n)]])+np.outer(z,z)
    L=np.linalg.inv(np.block([[K,E],[E.T,np.eye(3*n)]]))-np.eye(5*n)
    S=np.linalg.inv(K-.25/n)-np.eye(2*n) # rejected half-projector
    G=L[:2*n,:2*n]-S+.25/n
    J,U=L[2*n:,2*n:],L[:2*n,2*n:]
    wrong=reference(n*p,n*S,n*G,n*J,n*U,s).sum()
    print('n=8 original %.13f half-projector %.13f full projector %.13f'%(exact,wrong,test.sum()))
    print('difference minus 8/27 %.2g'%(exact-wrong-8/27))
    require(abs(exact-test.sum())<1.e-11 and abs(exact-wrong)>.2,'projector comparison')
    data=(DATA/'quadrature-sample.txt').read_text(encoding='ascii').splitlines()
    row=next(line for line in data if line.startswith('4 '))
    terms=values(4,list(map(int,row.split()[1:])))
    print('m=4 pair terms',*(decimal(x,14) for x in terms[-3:]))
    print('m=4 doubled pairs',decimal(sum(terms)+sum(terms[-3:]),14),'correct',decimal(sum(terms),14))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--all',action='store_true',help='also repeat the numerical generator and matrix tests')
    p.add_argument('--digits',type=int,default=72)
    a=p.parse_args()
    polynomial_checks()
    if a.all:
        gauge_checks(a.digits)
        normalization_checks()
