"""Build a high-precision ordinary-diagonal candidate. Uses python-flint.
The separate diagonal_edge.py reads only its final integer coefficients.
"""
import argparse,json
from math import comb,factorial
from pathlib import Path
from flint import fmpz,fmpz_poly as Poly,fmpz_mat as Mat
from check_diagonal import powers as bernstein_to_powers

def refine(d,digits):
    assert d>=16 and digits>=25
    S=10**digits
    F=factorial(2*d+1)
    fact=[fmpz(factorial(i)) for i in range(2*d+2)]
    def rev(p):
        return p(Poly([1,-1]))
    def corr(p,q):
        a=Poly([v*fact[i] for i,v in enumerate(p.coeffs())])
        b=Poly([v*fact[i] for i,v in enumerate(rev(q).coeffs())])
        return rev(Poly([0]+[v*(F//fact[i+1]) for i,v in enumerate((a*b).coeffs())]))
    t=[Poly([1]),Poly([-1,2])]
    while len(t)<=d:t.append(2*t[1]*t[-1]-t[-2])
    basis=Mat([[p[i] for p in t] for i in range(d+1)])
    m=4*d+1
    cosine=Mat([[(comb(2*j,j+i)<<(2*(m-j)+int(i>0))) if j>=i else 0
                 for j in range(m+1)] for i in range(d+1)])
    def project(p,den):
        scale=fmpz(den)<<(2*m)
        assert p.degree()<=m
        y=cosine*Mat(m+1,1,p.coeffs()+[0]*(m-p.degree()))
        a=[int((x+scale//2)//scale) for x in y.entries()]
        return a,Poly((basis*Mat(d+1,1,a)).entries())
    def start(row):
        return project(Poly(bernstein_to_powers(row))*(S//10**10),1)
    init=Path(__file__).resolve().parents[1]/'data'/'diagonal.txt'
    (a,A),(l,L)=map(start,zip(*[list(map(int,s.split())) for s in init.read_text().splitlines()]))
    den=F*S**3
    for j in range(2000):
        old=a+l
        Q=corr(L,A)
        a,A=project(A*(3*den-A*(Q+rev(Q))),2*den)
        l,L=project(L*(2*den-L*(F*S*S+corr(A,A))),den)
        assert not any(a[1::2])
        dist=max(abs(x-y) for x,y in zip(old,a+l))
        if j%40==0 or dist<=10:
            print('cycle',j+1,'largest change in scaled coefficients',dist,flush=True)
        if dist<=10:break
    else:raise ArithmeticError('failed to stabilize')
    print('degree',d,'digits',digits,'constant shift to vacancy',S-sum(l))
    l[0]+=S-sum(l)
    return dict(den=S,A=a,L=l)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--degree',type=int,default=160)
    p.add_argument('--digits',type=int,default=145)
    p.add_argument('--export',type=Path,required=True)
    a=p.parse_args()
    a.export.write_text(json.dumps(refine(a.degree,a.digits),indent=2)+'\n',encoding='ascii')
