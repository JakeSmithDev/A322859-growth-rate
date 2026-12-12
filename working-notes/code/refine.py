"""Generate a higher-precision trial for *additional* independent checks.
This is not the Legendre/Newton calculation used in the main report.
Iteration and interpolation here do not need certified error estimates.
Check the resulting polynomials with certify.py and the proof in the note.
"""
import argparse
from pathlib import Path
import json
from mpmath import mp
from flint import fmpz_mat

def plus(p,q):
    return [a+b for a,b in zip(p,q)]
def sym(p):
    return [(a+b)//2 for a,b in zip(p,p[::-1])]

def collocation(d,digits):
    n=d+1
    places=max(55,digits+22)
    mp.dps=places+12
    S=10**places
    def nearest(t):return int(mp.nint(t*S))
    # Interpolate on Chebyshev roots. The Gauss rule inside each
    # correlation integral integrates a product of two trial polynomials.
    angle=[(j+mp.mpf('.5'))*mp.pi/n for j in range(n)]
    cosine=[[mp.cos(k*t) for t in angle] for k in range(n)]
    x=[(1+v)/2 for v in cosine[1]]
    w=[(-1)**j*mp.sin(t) for j,t in enumerate(angle)]
    q,wt=mp.gauss_quadrature(n,'legendre')
    y=[(1+v)/2 for v in q]
    def interp(t):
        for j,s in enumerate(x):
            if abs(t-s)<mp.eps*4:
                return [S*int(i==j) for i in range(n)]
        terms=[u/(t-s) for u,s in zip(w,x)]
        h=1/mp.fsum(terms)
        return [nearest(h*u) for u in terms]
    T=fmpz_mat([interp((1-t)*s) for t in x for s in y])
    W=[[nearest((1-t)*v/2) for v in wt] for t in x]
    def corr(p,q):
        a=(T*fmpz_mat(n,1,p)).entries()
        b=(T*fmpz_mat(n,1,q[::-1])).entries()
        return [int(sum(W[i][j]*a[n*i+j]*b[n*i+n-1-j] for j in range(n)))//(S**4)
                for i in range(n)]
    D=10**digits
    def coeff(vals,refl):
        return [0 if k%2 and refl else int(mp.nint(
                mp.fsum(q*v for q,v in zip(col,vals))*D*(2 if k else 1)/(n*S)))
                for k,col in enumerate(cosine)]
    return S,x,corr,coeff

def propose(d,digits):
    n=d+1
    D=10**digits
    S,x,corr,coeff=collocation(d,digits)
    places=max(55,digits+22)
    def inv(p):return [S*S//x for x in p]
    A=B=L=M=[S]*n
    for step in range(400):
        old=A+B+L+M
        A=inv(sym(plus(corr(B,L)[::-1],corr(M,B))))
        B=inv(plus(corr(A,M[::-1])[::-1],corr(L[::-1],A)))
        norm=sum(A)
        A=[v*n*S//norm for v in A]
        B=[v*norm//(n*S) for v in B]
        L=inv([S+x//2 for x in corr(B,A)[::-1]])
        M=inv([S+x for x in sym(corr(A,B))])
        err=max(abs(x-y) for x,y in zip(old,A+B+L+M))
        if err<10**8:break
    else:raise ArithmeticError("iteration did not converge")
    print('degree',d,'digits',digits,'cycles',step+1,
          'last sup increment x 10^'+str(places),err)
    return dict(den=D,A=coeff(A,True),B=coeff(B,False),L=coeff(L,False),M=coeff(M,True))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--degree',type=int,default=26)
    p.add_argument('--digits',type=int,default=31)
    p.add_argument('--export',type=Path,required=True)
    a=p.parse_args()
    data=propose(a.degree,a.digits)
    a.export.write_text(json.dumps(data,indent=2)+'\n',encoding='ascii')

if __name__=='__main__':main()
