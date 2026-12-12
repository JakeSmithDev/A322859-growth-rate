"""Exact rational verifier for the continuum value in A322859.

Usage: python code/certify.py [witness.json]
Only Python 3.9+ standard-library integer and Fraction arithmetic is used.
See the proof for why the four one-dimensional checks suffice.
"""
from fractions import Fraction as F
from math import comb, lcm, factorial
from itertools import zip_longest
from pathlib import Path
import argparse
import json

def require(condition, message):
    if not condition:
        raise ArithmeticError(message)

def add(p,q):
    return [x+y for x,y in zip_longest(p,q,fillvalue=0)]

def scale(p,k):
    return [x*k for x in p]

def product(p,q):
    a = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        if x:
            for j,y in enumerate(q):
                a[i+j] += x*y
    return a

def rev(p):
    # p(1-t)
    return [(-1)**j*sum(p[i]*comb(i,j) for i in range(j,len(p)))
            for j in range(len(p))]

def cheb(p,den):
    # Input coefficients in T_k(2t-1), output monomial coefficients.
    f,g = [1],[-1,2]
    result = [0]
    for a in p:
        result = add(result,scale(f,a))
        f,g = g,add(product([-2,4],g),scale(f,-1))
    return scale(result,F(1,den))

def corr(p,q):
    # C(p,q)(t) = integral_0^(1-t) p(x) q(t+x) dx
    v = [F(0)]*(len(p)+len(q))
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            for k in range(j+1):
                d = i+k+1
                c = a*b*F(comb(j,k),d)
                for h in range(d+1):
                    v[j-k+h] += c*comb(d,h)*(-1)**h
    return v

def average_with_reverse(p):
    return scale(add(p,rev(p)), F(1,2))

def interval(p,degree=256):
    # Range enclosure from coefficients in the Bernstein basis of degree D.
    D = max(degree,len(p)-1)
    a = [x/F(comb(D,k)) for k,x in enumerate(p)]
    b = [sum(a[k]*comb(i,k) for k in range(min(len(p),i+1)))
         for i in range(D+1)]
    return min(b),max(b)

def integral(p):
    return sum(x/F(i+1) for i,x in enumerate(p))

def decimal(x,places=27,up=False):
    n = x*10**places
    a = -((-n.numerator)//n.denominator) if up else n.numerator//n.denominator
    lo,hi = divmod(abs(a),10**places)
    return ("-" if a<0 else "") + str(lo) + "." + str(hi).zfill(places)

def show(tag,ab,places=27):
    print(tag, "[%s, %s]" % (decimal(ab[0],places),decimal(ab[1],places,True)))

def series_log(p,center,box,K=72):
    # log(p) = log(center) + log(1+q), q=(p-center)/center.
    # For the constant use log(center)=2 atanh((center-1)/(center+1)).
    q = scale(add(p,[-center]),1/center)
    r = max(abs(x/center-1) for x in box)
    require(r<1,"log series would not converge")
    t = (center-1)/(center+1)
    require(abs(t)<1,"atanh series would not converge")
    z = sum(2*t**k/k for k in range(1,K+1,2))
    err = (r**(K+1)/(1-r)+2*abs(t)**(K+1)/(1-abs(t)))/(K+1)
    # All polynomial powers below are integer arrays with one denominator.
    d = lcm(*(a.denominator for a in q))
    v = [int(a*d) for a in q]
    w = [1]
    L = lcm(*range(1,(len(q)-1)*K+2))
    for k in range(1,K+1):
        w = product(v,w)
        moment = sum(a*(L//(i+1)) for i,a in enumerate(w))
        z += F((-1)**(k+1)*moment, k*L*d**k)
    return z,err

def exponential(x,K=36):
    # |x| < 1. Beyond degree K, successive absolute ratios are at most 1/2.
    require(abs(x)<1,"exponential argument out of range")
    y = F(1)
    for k in range(K,0,-1):
        y = 1+x*y/k
    e = 2*abs(x)**(K+1)/factorial(K+1)
    return y-e,y+e

def verify(path,deep=False):
    a = json.loads(path.read_text(encoding="ascii"))
    require(type(a["den"]) is int and a["den"]>0,"invalid denominator")
    names = ["A","B","L","M"]
    for name in names:
        require(a[name] and all(type(z) is int for z in a[name]),"integer input required")
    A,B,L,M = weights = [cheb(a[j],a["den"]) for j in names]
    require(A==rev(A) and M==rev(M),"reflection symmetry")
    boxes = [interval(p) for p in weights]
    for j,box in zip(names,boxes):
        show(j,box,12)
        require(box[0]>0,"positivity")
    # Let z=2y. B is given on 0<=z<=1 and reflected onto 1<=z<=2.
    # H on the three score panels is L, M, rev(L).
    r0 = add(rev(corr(B,L)),corr(M,B))
    row = product(A,average_with_reverse(r0))
    col = product(B,add(rev(corr(A,rev(M))),corr(rev(L),A)))
    cL = scale(rev(corr(B,A)),F(1,2))
    cM = average_with_reverse(corr(A,B))
    scoreL = product(L,add([1],cL))
    scoreM = product(M,add([1],cM))
    mass = integral(row)
    require(mass == integral(col) == 2*integral(product(L,cL))+integral(product(M,cM)),
            "integrated identities")
    eps = F(0)
    for label,p in zip(["row-1","col-1","scoreL-1","scoreM-1"],[row,col,scoreL,scoreM]):
        ab = interval(add(p,[-1]))
        show(label,ab,33 if deep else 19)
        eps = max(eps,*map(abs,ab))
    hmin = min(boxes[2][0],boxes[3][0])
    gmin = boxes[0][0]*boxes[1][0]*hmin
    require(3*eps<gmin and F(5,2)*eps<hmin,"repair can violate positivity")
    gap = (9/gmin+F(75,4)/hmin)*eps**2
    print("repair gap <=",decimal(gap,58 if deep else 33,True))
    if deep:
        require(gmin>F(3,5) and hmin>F(1,2) and boxes[0][1]*boxes[1][1]*max(
                boxes[2][1],boxes[3][1])<8,'trial bounds')
        require(eps<F(4,10**22),'large residual for the refined trial')
    # D = -1 - int log A - int log B - int log H + int G + int H - 3
    value = mass + 2*integral(L) + integral(M) - 4
    error = F(0)
    for p,c,box,m in zip(weights,[F(1),F(3,2),F(3,4),F(1,2)],boxes,[1,1,2,1]):
        z,e = series_log(p,c,box,116 if deep else 72)
        value -= m*z
        error += m*e
    print("log truncation error <=",decimal(error,60 if deep else 34,True))
    lower,upper = value-error-gap,value+error
    places=50 if deep else 27
    show("sup Phi",(lower,upper),places)
    # Round outward before exponentiating to keep integer sizes moderate.
    lo,hi = F(decimal(lower,places+4)),F(decimal(upper,places+4,True))
    rl,rh = exponential(lo,46 if deep else 36)[0],exponential(hi,46 if deep else 36)[1]
    show("exp(sup Phi)",(rl,rh),places)
    return lower,upper,rl,rh

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("path",type=Path,nargs="?")
    parser.add_argument("--deep",action="store_true")
    args=parser.parse_args()
    filename="refined.json" if args.deep else "witness.json"
    verify(args.path or Path(__file__).resolve().parents[1]/"data"/filename,args.deep)
