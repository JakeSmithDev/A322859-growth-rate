"""Construct a witness for the full-permutation zero-availability bound."""
from argparse import ArgumentParser
from pathlib import Path
from math import isqrt
from flint import fmpz,fmpz_poly as Poly
import json
from polish import Solve,rev,extrapolate,factor_tables

def trial(d,places,limit,batch):
    a=Solve(d,places)
    a.f,a.r=factor_tables(2*d+2)
    S=a.S
    def mul(U,V):
        return Poly([(z+S//2)//S for z in (U*V).coeffs()])
    def conv(A,B):
        return a.corr(A,B)
    def cross(A,B):
        return rev(conv(A,rev(B)))
    def update(A,Y):
        P=A*(5*S*S-A*Y)
        return a.cosine(Poly([(z+2*S*S)//(4*S*S) for z in P.coeffs()]),d)
    def pieces(x):
        return [x[j*(d+1):(j+1)*(d+1)] for j in range(7)]
    def step(x):
        A,B,F,D,L,M,H=map(a.powers,pieces(x))
        C0=conv(D,M)+cross(rev(D),L)
        C1=conv(D,H)+cross(rev(D),M)
        R0=conv(A,B)
        R1=conv(A,F)+cross(rev(A),B)
        K0,K1=mul(B,C0),mul(F,C1)
        E0,E1=mul(B,R0),mul(F,R1)
        ya=cross(B,K0)+cross(F,K1)+conv(rev(B),K1)
        yb=cross(A,K0)+conv(rev(A),K1)+mul(C0,R0)
        yf=cross(A,K1)+mul(C1,R1)
        yd=conv(E0,rev(L))+cross(M,E0)+conv(E1,rev(M))+cross(H,E1)
        yl=S+conv(rev(D),E0)
        ym=S+cross(D,E0)+conv(rev(D),E1)
        yh=S+cross(D,E1)
        w,b,f,g,l,m,h=[update(p,y) for p,y in zip([A,B,F,D,L,M,H],[ya,yb,yf,yd,yl,ym,yh])]
        # Two independent constants scale the row multipliers.
        t,u=w[0],g[0]
        if min(t,u)<=0:raise ArithmeticError('lost positivity')
        q=fmpz(isqrt(int(t*u)))
        w=[(v*S+t//2)//t for v in w]
        g=[(v*S+u//2)//u for v in g]
        b,f=[[(v*q+S//2)//S for v in z] for z in (b,f)]
        return w+b+f+g+l+m+h
    x=sum(([S*j//5]+[fmpz(0)]*d for j in (5,4,4,5,4,4,4)),[])
    for r in range(limit):
        states,changes=[],[]
        for i in range(batch):
            z=step(x)
            change=[v-u for u,v in zip(x,z)]
            error=max(map(abs,change))
            if not i:
                bits=error.bit_length()
                print('sweep',r*batch+i+1,'max change bits',bits,flush=True)
            x=z
            if error<1000:
                print('converged degree',d,'digits',places,'batch',batch,
                      'sweeps',r*batch+i+1,'last change',error)
                return S,pieces(x)
            if error>10*S:raise ArithmeticError('divergent iteration')
            states.append(x)
            changes.append(change)
        x=extrapolate(states,changes,bits)
    raise ArithmeticError('iteration budget exhausted')

def save(file,S,coeff):
    a,b,f,d,l,m,h=coeff
    low=lambda p:sum(p[::2])-sum(p[1::2])
    def join(p,L,R):
        u=[2*v for v in p]
        x=L-low(p)
        y=R-sum(p)
        u[0]+=x+y
        u[1]+=y-x
        return list(map(int,u))
    def dbl(p):return list(map(int,[2*v for v in p]))
    data=dict(den=int(2*S),A=dbl(a),B=join(b,low(b),low(f)),F=dbl(f),D=dbl(d),
              L=join(l,S,low(m)),M=dbl(m),H=join(h,sum(m),S))
    file.write_text(json.dumps(data,indent=1)+'\n',encoding='ascii')

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--degree',type=int,default=64)
    p.add_argument('--digits',type=int,default=72)
    p.add_argument('--limit',type=int,default=80)
    p.add_argument('--batch',type=int,default=20)
    p.add_argument('--export',required=True,type=Path)
    o=p.parse_args()
    save(o.export,*trial(o.degree,o.digits,o.limit,o.batch))
if __name__=='__main__':main()
