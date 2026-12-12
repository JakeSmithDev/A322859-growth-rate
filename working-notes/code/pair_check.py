"""Rational enclosure for a nearly blocked parity. Standard library only."""
from fractions import Fraction as F
from math import factorial
import argparse,json
from pathlib import Path
from certify import require,decimal,show,rev,add,scale,product,integral,exponential
from edge import powers,bound_abs,log_near_one
from group_check import derivative,mul
DATA=Path('data')

def read(alpha):
    lines=(DATA/'group-check.txt').read_text(encoding='ascii').splitlines()
    row=next(r for r in lines if r.startswith(alpha+' ['))
    return tuple(map(F,row.split('[')[1].rstrip(']').split(', ')))

def verify(path,n):
    doc=json.loads(path.read_text(encoding='ascii'))
    S=doc['den']
    c=doc['W']
    d=len(c)-1
    require(d>0 and type(S) is int and S>0 and all(type(x) is int for x in c),'input')
    W=powers(c)
    spread=sum(map(abs,c[1:]))
    lo,hi=F(c[0]-spread,S),F(c[0]+spread,S)
    slope=F(2*sum(j*j*abs(v) for j,v in enumerate(c)),S)
    print('degree',d,'scale bits',S.bit_length())
    print('W lower',decimal(lo,17),'upper',decimal(hi,17,True),'slope <=',decimal(slope,17,True))
    require(F(2,5)<lo<hi<2 and slope<2,'range')
    fact=[factorial(j) for j in range(2*d+2)]
    K=fact[-1]
    def conv(P,Q):
        z=product([v*fact[i] for i,v in enumerate(P)],[v*fact[i] for i,v in enumerate(Q)])
        return [0]+[v*(K//fact[i+1]) for i,v in enumerate(z)]
    Y=add(conv(W,W),scale(rev(conv(W,rev(W))),2))
    N=K*S**3
    require(Y[0]==2*K*integral(product(W,W)),'center')
    require(sum(Y)==K*integral(product(W,rev(W))),'boundary')
    R=product(W,Y)
    E=add(R,[-N])
    eps=bound_abs(E)/N
    require(0<eps<F(1,10**20),'trial not accurate')
    print('row residual <=',decimal(eps,n+10,True))
    # Check the radial identity without logarithms, on the same trial.
    X=mul([0,1],derivative(W),Y)
    require(3*integral(X)==3*sum(R)-2*integral(R),'radial identity')
    delta=(3*sum(E)-integral(E))/N-3*integral(product(X,E))/N**2
    require(abs(delta)<16*eps,'integral correction')
    print('correction floor',decimal(delta,n+10))
    print('error 320 epsilon squared <=',decimal(320*eps*eps,2*n,True))
    w=F(sum(W),S)
    u,v=log_near_one(w,n+8)
    log2=[a+b for a,b in zip(log_near_one(F(3,2),n+8),log_near_one(F(4,3),n+8))]
    a,b=read('rate')
    c1,c2=read('log rate')
    require(0<a<b<1 and -1<c1<c2<0,'alpha interval')
    lower,upper=1-3*v+delta-320*eps**2,1-3*u+delta+320*eps**2
    h0,h1=exponential(-F(1,2),100)
    r0,r1=[(1+delta+j*1024*eps**2)/w**3 for j in (-1,1)]
    require(F(1,3)<lower<upper<2*log2[0]-1 and 0<r0<r1<1,'entropy')
    for name,(L,H) in [
        ('pair entropy',(lower,upper)),
        ('log count per k less log k',(lower-2,upper-2)),
        ('count root divided by k',(r0*h0**2,r1*h1**2)),
        ('log probability per k',(lower-1-2*log2[1]-c2,upper-1-2*log2[0]-c1)),
        ('probability root',(r0/(4*b),r1/(4*a)))]:
        require(L<H and round(L,n)==round(H,n),'rounding '+name)
        show(name,(L,H),n+6)
        print(name,'rounded',decimal(round(L,n),n))
    print('All hexagon tests passed.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--file',type=Path,default=DATA/'pair.json')
    p.add_argument('--places',type=int,default=64)
    o=p.parse_args()
    verify(o.file,o.places)

if __name__=='__main__':main()
