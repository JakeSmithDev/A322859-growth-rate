"""A second computation of the limiting covariance and likelihood constants.

Uses data/green.json for the centered K of (324e) and a separate polynomial
trial for (I+K)^(-1)-I. NumPy proposes only the trial. All residuals and
integrals for the --read command use only integers and fractions.
"""
import argparse
from fractions import Fraction as F
from math import lcm,comb
from pathlib import Path
import json
from flint import fmpz_mat as Z

from law_projection import signed_kernel,DEG,KAPPA,DATA,norm_squared
from fredholm import plus,sqrt_interval
from green import lift_polynomial,project
from green_check import residual,tri_norm
from block_variance import log_trial,mean,cmul
from edge import powers
from certify import decimal,exponential,show

def pieces(raw):
    # raw is the upper triangle. Recover the other one by transposition.
    W={(i,j):raw[i][j] for i in range(2) for j in range(2)}
    K={(j,i):{(b,a):x for (a,b),x in p.items()} for (i,j),p in W.items()}
    V={k:plus(K[k],W[k],-1) for k in W}
    return K,V,W

def proposed(den,pol,d,degree,prec,scale):
    K,V,W=pieces(pol)
    y=lift_polynomial(2,W,V,[1,1],DEG,den,degree,prec)
    return project(y,2,degree,d,10**prec,scale)

def unpack(rows,d):
    pairs=[(i,k-i) for k in range(d+1) for i in range(k+1)]
    assert len(rows)==len(pairs) and all(len(row)==4 and all(type(v) is int for v in row)
                                        for row in rows)
    return [[{p:r[2*i+j] for p,r in zip(pairs,rows) if r[2*i+j]} for j in range(2)]
            for i in range(2)]

def check(den,pol,d,scale,inv):
    K,V,W=pieces(pol)
    _,C,B=pieces(inv)
    norm=F(0)
    for above,A,q in residual(K,V,W,B,C,2,den,scale,DEG,d):
        deg=d+DEG+1
        polys=[[{} for j in range(2)] for i in range(2)]
        for r,row in enumerate(A.tolist()):
            a,i=divmod(r,2)
            for s,x in enumerate(row):
                if not x:continue
                b,j=divmod(s,2)
                assert a+b<=deg
                polys[i][j][(a,b) if above else (b,a)]=int(x)
        bound=max(tri_norm(p,deg,q) for r in polys for p in r)
        print('residual','upper' if above else 'lower','<=',decimal(bound,32,True))
        norm=max(norm,bound)
    return norm

def contrast(sig,inv,scale):
    # 4 times the HS inner product with 1-max(y,y'). Two triangles.
    total=F(0)
    for i in range(2):
        for j in range(2):
            # y_i=(2i+t)/4, y_j=(2j+w)/4. On t<w the former is larger iff i>j.
            sign=1 if i>j else -1
            # The two crossed terms sum to 1-|y_i+y_j-1|.
            # y_i+y_j>1 precisely when i=j=1 (off null boundaries).
            side=-1 if i==j==1 else 1
            c=4-2*sign*(i-j)+sig*(4+side*(2*(i+j)-4))
            l=side*sig-sign
            r=side*sig+sign
            for (a,b),v in inv[i][j].items():
                t=a+b+2
                total+=F(v*c,(a+1)*t)+F(v*l,(a+2)*(t+1))+F(v*r,(a+1)*(t+1))
    return total/(4*scale)

def cross(pol,inv,den,scale):
    u=F(0)
    for i in range(2):
        for j in range(2):
            vals={}
            for (a,b),x in pol[i][j].items():
                for (l,r),y in inv[i][j].items():
                    key=a+l,a+b+l+r
                    vals[key]=vals.get(key,0)+x*y
            u+=sum(F(v,(a+1)*(b+2)) for (a,b),v in vals.items())
    return (2*u)/(den*scale)

def variance(inv,d,scale):
    # Center the trial polynomial b(z). It is sampled at t/2 and 1-t/2.
    s,D,err,_=log_trial()
    assert err<F(1,10**69) and 2*sum(map(abs,s))<D
    mu=mean(s)
    base=(mean(cmul(s,s))/2-mu*mu)/(2*D*D)
    co=powers(s)
    z=mu.denominator
    co=[v*z for v in co]
    co[0]-=mu.numerator
    D*=z
    n=len(co)-1
    h=[v*2**(n-i) for i,v in enumerate(co)]
    p=[h,[(-1)**i*sum(h[k]*comb(k,i)*2**(k-i) for k in range(i,n+1)) for i in range(n+1)]]
    D*=2**n
    assert sum(F(v,i+1) for r in p for i,v in enumerate(r))==0
    assert sum(F(x*y,i+j+1) for r in p for i,x in enumerate(r) for j,y in enumerate(r))==4*D**2*base
    # Integrate p_i(t)*t^a * p_j(w)*w^b exactly on t<w.
    m=n+d+1
    L=lcm(*range(1,2*m+1))
    H=Z([[(L//(a+1))*(L//(a+b+2)) for b in range(m)] for a in range(m)])
    B=[Z([[0]*a+r+[0]*(d-a) for a in range(d+1)]) for r in p]
    val=0
    for i in range(2):
        A=B[i]*H
        for j in range(2):
            T=A*B[j].transpose()
            val+=sum(x*int(T[a,b]) for (a,b),x in inv[i][j].items())
    return base,base+F(val,2*D**2*L**2*scale)

def leading():
    # Ratio of the difference and sum determinant products in Section 15.
    lines=(DATA/'fredholm-deep.txt').read_text(encoding='ascii').splitlines()
    det=[F(line.split()[2]) for line in lines if line.startswith('det >= ')]
    assert len(det)==4 and all(F(1,2)<x<1 for x in det)
    x,y,z,w=det
    lo,hi=sqrt_interval(2*z*w/(x*y),2*z*w/(x*y),35)
    r=F(3,10**19)
    return lo*exponential(-r)[0],hi*exponential(r)[1]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    choice=parser.add_mutually_exclusive_group(required=True)
    choice.add_argument('--read',type=Path)
    choice.add_argument('--write',type=Path)
    parser.add_argument('--degree',type=int,default=30)
    args=parser.parse_args()
    raw=json.loads(args.read.read_bytes()) if args.read else {'degree':args.degree,'scale':10**48}
    d=raw['degree']
    scale=raw['scale']
    assert type(d) is int and type(scale) is int and 1<=d<=64 and 0<scale
    print('signed inverse trial degree',d,'scale',scale,flush=True)
    eW=F(2,3)
    nsq=ip=trace=normK=bound=F(0)
    for sig in (1,-1):
        print('sign',sig,flush=True)
        den,pol=signed_kernel(sig)
        tag='sign'+str(sig)
        if args.write:
            raw[tag]=proposed(den,pol,d,88,70,scale)
        inv=unpack(raw[tag],d)
        local=check(den,pol,d,scale,inv)
        bound=max(bound,local)
        eW+=contrast(sig,inv,scale)
        trace+=sum(F(v,den*(a+b+1)) for i in range(2) for (a,b),v in pol[i][i].items())
        normK+=norm_squared(den,pol)
        nsq+=norm_squared(scale,inv)
        ip+=cross(pol,inv,den,scale)
        if sig==1:base,val=variance(inv,d,scale)
    print('max residual <=',decimal(bound,32,True))
    assert normK<(F(1,2)-KAPPA)**2 and nsq<F(1,4)
    # Eight signed entries in the combined HS norm. The true inverse has norm <=1.
    radius=3*bound+F(3,2)*KAPPA
    print('inverse HS error <=',decimal(radius,32,True))
    print('uniform variance',decimal(base,24))
    def output(name,x,e):
        show(name,(x-e,x+e),21)
    output('valid variance',val,radius/8+F(1,10**68))
    output('valid mean W',eW,4*radius)
    output('sum mu',trace+ip,4*KAPPA+(KAPPA+radius)/2)
    output('valid var(X+U)',nsq/8,radius/8)
    b=leading()
    show('independent B0',b,22)
    assert bound<F(1,10**21)
    if args.write:
        args.write.write_text(json.dumps(raw,separators=(',',':'))+'\n',encoding='ascii')
    if args.read:
        line=(DATA/'law-distance.txt').read_text(encoding='ascii').splitlines()
        def compare(tag,l,h):
            s,=[t for t in line if t.startswith(tag+' [')]
            a,z=map(F,s.split('[')[1].split(']')[0].split(', '))
            assert a<l<h<z
        compare('B0',*b)
        rm=4*KAPPA+(KAPPA+radius)/2
        compare('sum mu',trace+ip-rm,trace+ip+rm)
        print('Both independent bounds lie inside the spectral enclosures.')
if __name__=='__main__':main()
