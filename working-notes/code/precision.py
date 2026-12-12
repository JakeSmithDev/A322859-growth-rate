"""Propose a high-degree witness using projected polynomial corrections.

Only the generation step uses python-flint. edge.py independently checks
the resulting file using standard-library Python integers.
"""
from flint import fmpz, fmpz_mat, fmpz_poly as Poly
from pathlib import Path
from math import comb, factorial
import argparse
import json

def propose(degree,digits,initial,*,gauge=True,limit=2000):
    d=degree
    if d<26 or not 30<=digits<=1000:raise ValueError('trial dimensions')
    S=10**digits
    F=factorial(2*d+1)
    tab=[fmpz(factorial(i)) for i in range(2*d+2)]
    to_scale=[F//p for p in tab]
    variable=Poly([1,-1])
    recip=lambda p:p(variable)
    def corr(a,b):
        # Integer output scaled by F relative to the two input polynomials.
        u=Poly([z*tab[i] for i,z in enumerate(a.coeffs())])
        v=Poly([z*tab[i] for i,z in enumerate(recip(b).coeffs())])
        c=Poly([0]+[z*to_scale[i+1] for i,z in enumerate((u*v).coeffs())])
        return recip(c)
    # Map coefficients of T_i(2t-1) to ordinary power coefficients.
    t=[Poly([1]),Poly([-1,2])]
    for i in range(2,d+1):t.append(2*t[1]*t[-1]-t[-2])
    basis=fmpz_mat([[p[i] for p in t] for i in range(d+1)])
    # Keep the first d+1 shifted cosine coefficients of polynomials
    # of degree <=4d+1. The matrix has common denominator 4^m.
    m=4*d+1
    project=fmpz_mat([[(comb(2*j,j+i)<<(2*(m-j)+int(i>0))) if j>=i else 0
                       for j in range(m+1)] for i in range(d+1)])
    denom=2*S**3*F
    scale=fmpz(denom)<<(2*m)
    def powers(x):return Poly((basis*fmpz_mat(d+1,1,x)).entries())
    def improve(T,mult):
        # T has scale S. mult is the present row, column, or vacancy
        # expression with denominator denom. Multiply by 2 - mult/denom.
        a=T*(2*denom-mult)
        if a.degree()>m:raise ArithmeticError('correction degree')
        c=a.coeffs()
        z=project*fmpz_mat(m+1,1,c+[0]*(m+1-len(c)))
        r=[int((x+scale//2)//scale) for x in z.entries()]
        return r,powers(r)
    def start(key):
        c=initial[key]
        return [(v*S+initial['den']//2)//initial['den'] for v in c]+[0]*(d+1-len(c))
    a,b,l,h=map(start,'ABLM')
    A,B,L,H=map(powers,(a,b,l,h))
    for step in range(1,limit+1):
        old=a+b+l+h
        row=recip(corr(B,L))+corr(H,B)
        a,A=improve(A,A*(row+recip(row)))
        col=recip(corr(A,H))+corr(recip(L),A)
        b,B=improve(B,2*B*col)
        # Fix the gauge. Without it finite projections can drift in the
        # reciprocal scale A -> r A, B -> B/r even near a fixed product.
        if gauge:
            norm=a[0]
            a=[(v*S+norm//2)//norm for v in a]
            b=[(v*norm+S//2)//S for v in b]
            A,B=map(powers,(a,b))
        l,L=improve(L,L*(2*F*S*S+recip(corr(B,A))))
        mid=corr(A,B)
        h,H=improve(H,H*(2*F*S*S+mid+recip(mid)))
        if any(a[1::2]) or any(h[1::2]):raise ArithmeticError('lost reflection')
        change=max(abs(x-y) for x,y in zip(old,a+b+l+h))
        if step==1 or step%40==0:
            print('step',step,'largest scaled change in coefficients',change,flush=True)
        if change<=10:break
    else:raise ArithmeticError('trial failed to stabilize')
    print('degree',d,'digits',digits,'cycles',step,'last scaled change',change)
    # Correct the outer panel by an affine function so that L(0)=1
    # and L(1)=H(0) hold exactly. Double the common denominator.
    l0=S-sum(l[::2])+sum(l[1::2])
    l1=sum(h[::2])-sum(l)
    dub=lambda p:[2*v for v in p]
    r=dub(l)
    r[0]+=l0+l1
    r[1]+=l1-l0
    print('outer-panel endpoint corrections in input units',l0,l1)
    return dict(den=2*S,A=dub(a),B=dub(b),L=r,M=dub(h))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--degree',type=int,default=160)
    parser.add_argument('--digits',type=int,default=150)
    parser.add_argument('--export',type=Path,required=True)
    args=parser.parse_args()
    initial=json.loads((Path(__file__).resolve().parents[1]/'data/refined.json').read_text())
    trial=propose(args.degree,args.digits,initial)
    args.export.write_text(json.dumps(trial,indent=2)+'\n',encoding='ascii')
if __name__=='__main__':main()
