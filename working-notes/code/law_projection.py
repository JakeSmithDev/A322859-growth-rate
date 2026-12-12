"""Rigorous compression of the limiting likelihood operator in Section 38.

The only analytic input is the error (C.7) for data/green.json. The
eigenvectors from numpy are trials. All residuals and the stored spectrum
are checked with integers or fractions. Requires numpy and python-flint.
"""
import argparse
from functools import lru_cache
from fractions import Fraction as F
import json
from math import comb,factorial,isqrt,lcm
import os
from pathlib import Path

os.environ.setdefault('OPENBLAS_NUM_THREADS','6')
import numpy as np
from flint import fmpz_mat as Z
from certify import decimal

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data'
S=1<<60
SQ=1<<96
TRIAL=json.loads((DATA/'green.json').read_text(encoding='ascii'))
DEG=27
KAPPA=F(7,10**18)

def sqrtup(x,bits=120):
    assert x>=0
    return F(1+isqrt((x.numerator<<(2*bits))//x.denominator),1<<bits)

def signed_kernel(sign):
    """Upper triangle in two folded column types, centered in the plus block."""
    size=TRIAL['degree']
    assert size+1==DEG
    raw=TRIAL['full'+str(sign)]
    assert len(raw)==(size+1)*(size+2)//2
    iq=TRIAL['scale']
    # Rows and columns numbered 1 and 2, after the row-coordinate type.
    p=[[{} for j in range(2)] for i in range(2)]
    r=[[F(0)]*(DEG+1) for i in range(2)]
    n=0
    for d in range(size+1):
        for a in range(d+1):
            b=d-a
            row=raw[n]
            assert len(row)==36
            n+=1
            for i in range(2):
                for j in range(2):
                    v=F(row[(i+1)*6+j+1],iq)
                    p[i][j][a,b]=v
                    # Integral in the second argument, upper triangle
                    # plus the reflected lower triangle in opposite types.
                    r[i][a]+=v/(b+1)
                    r[i][d+1]-=v/(b+1)
                    r[j][d+1]+=v/(a+1)
    if sign==1:
        t=sum(c/(a+1) for v in r for a,c in enumerate(v))
        for i in range(2):
            for j in range(2):
                h=p[i][j]
                h[0,0]+=t/4
                for a in range(DEG+1):
                    h[a,0]=h.get((a,0),0)-r[i][a]/2
                    h[0,a]=h.get((0,a),0)-r[j][a]/2
    # Check centering one polynomial at a time.
    if sign==1:
        for i in range(2):
            w=[F(0)]*(DEG+2)
            for j in range(2):
                for (a,b),v in p[i][j].items():
                    w[a]+=v/(b+1)
                    w[a+b+1]-=v/(b+1)
                for (a,b),v in p[j][i].items():
                    w[a+b+1]+=v/(a+1)
            assert not any(w)
    q=lcm(*(v.denominator for row in p for h in row for v in h.values()))
    pol=[[{k:int(v*q) for k,v in h.items() if v} for h in row] for row in p]
    return q,pol

def norm_squared(q,pol):
    # Exact squared-integral norm using the two triangular restrictions.
    z=F(0)
    for row in pol:
        for h in row:
            d={}
            for (a,b),v in h.items():
                for (c,e),w in h.items():
                    idx=a+c,a+b+c+e
                    d[idx]=d.get(idx,0)+v*w
            z+=sum(F(x,(a+1)*(s+2)) for (a,s),x in d.items())
    return 2*z/(q*q)

def cubic(q,pol):
    """Six times the integral of the cyclic kernel over t<w<z."""
    V=lcm(*range(1,2*DEG+2))
    area=lcm(*range(1,3*DEG+4))
    ans=0
    for i in range(2):
        for k in range(2):
            h={}
            for j in range(2):
                for (a,b),v in pol[i][j].items():
                    for (e,f),w in pol[j][k].items():
                        z=v*w*(V//(b+e+1))
                        r=a,b+e+f+1
                        s=a+b+e+1,f
                        h[r]=h.get(r,0)+z
                        h[s]=h.get(s,0)-z
            # Integrate h(t,z)*pol[i][k](t,z) on t<z.
            terms={}
            for (a,b),v in h.items():
                for (e,f),w in pol[i][k].items():
                    r=a+e,a+b+e+f
                    terms[r]=terms.get(r,0)+v*w
            ans+=sum(x*(area//(a+1))*(area//(b+2)) for (a,b),x in terms.items())
    return F(6*ans,V*q**3*area**2)

def leg(j):
    # shifted Legendre on [0,1], by its differential formula
    return [(-1)**(j-i)*comb(j,i)*comb(j+i,i) for i in range(j+1)]

class Galerkin:
    def __init__(self,m,d):
        self.m=m
        self.d=d
        self.r=d+1
        self.n=m*(d+1)
        self.V=lcm(*range(1,2*DEG+2*d+3))
        self.roots=[[isqrt((2*l+1)*(2*j+1)*SQ**2)
                    for j in range(self.r)] for l in range(self.r)]
        assert (2*d+1)*S<SQ
        # Powers times unnormalized Legendre functions on each subinterval.
        def integral(l,k):
            by_power=sum(F(z,k+i+1) for i,z in enumerate(leg(l)))
            alt=(F(factorial(k)**2,factorial(k-l)*factorial(k+l+1))
                 if k>=l else F(0))
            assert alt==by_power and self.V%alt.denominator==0
            return int(alt*self.V)
        moments=[[integral(l,k) for k in range(DEG+1)] for l in range(self.r)]
        def shifted(t,l,p):
            return sum(comb(p,k)*t**(p-k)*moments[l][k]
                       for k in range(l,p+1))*m**(DEG-p)
        self.J=Z([[shifted(t,l,p) for p in range(DEG+1)]
                    for t in range(m) for l in range(self.r)])
        self.Jt=self.J.transpose()
        self.base=self.V**2*m**(2*DEG+1)

    @lru_cache(maxsize=None)
    def moment(self,l,j,p,q):
        # V^2 times integral for x<y in local coordinates on one bin
        z=0
        for a,v in enumerate(leg(l)):
            for b,w in enumerate(leg(j)):
                z+=v*w*(self.V//(p+a+1))*(self.V//(p+a+q+b+2))
        return z

    def diagonal(self,h,l,j):
        # Return a polynomial in the bin index.
        ans=[0]*(DEG+1)
        for (a,b),v in h.items():
            z=v*self.m**(2*DEG-a-b)
            for p in range(a+1):
                for q in range(b+1):
                    ans[a+b-p-q]+=z*comb(a,p)*comb(b,q)*self.moment(l,j,p,q)
        return ans

    def diag_block(self,h,k,l,j):
        a=self.diagonal(h,l,j)
        b=self.diagonal(k,j,l)
        def at(t):
            z=0
            for x,y in zip(reversed(a),reversed(b)):z=t*z+x+y
            return z
        return [at(t) for t in range(self.m)]

    def block(self,h,k,den):
        # h on the upper triangle, transpose of k below.
        d=self.r
        A=Z([[h.get((p,q),0) for q in range(DEG+1)] for p in range(DEG+1)])
        r=self.J*A*self.Jt
        base=den*self.base
        ds=base*SQ
        half=ds//2
        root=[[S*c for c in b] for b in self.roots]
        lim=(1<<62)*ds
        def scaled(a,l,j):
            # Check the exact value before the square-root multiplier.
            assert abs(a)<base*4
            v=a*root[l][j]+half
            assert -lim<v<lim
            return v//ds
        out=np.zeros((self.n,self.n),dtype=np.int64)
        for i in range(self.n):
            a=(i//d+1)*d
            out[i,a:]=[scaled(int(r[i,j]),i%d,j%d) for j in range(a,self.n)]
        for l in range(d):
            for j in range(d):
                z=self.diag_block(h,k,l,j)
                idx=np.arange(self.m)*d
                out[idx+l,idx+j]=[scaled(a,l,j) for a in z]
        return out

    def matrix(self,den,pol):
        n=self.n
        out=np.zeros((2*n,2*n),np.int64)
        for i in range(2):
            for j in range(2):
                cut=self.block(pol[i][j],pol[j][i],den)
                # Transpose only the entries in different bins.
                sub=out[i*n:(i+1)*n,j*n:(j+1)*n]
                rev=out[j*n:(j+1)*n,i*n:(i+1)*n]
                for a in range(n):
                    start=a//self.r*self.r
                    stop=start+self.r
                    sub[a,start:]=cut[a,start:]
                    rev[stop:,a]=cut[a,stop:]
        assert np.array_equal(out,out.T)
        return out

def dist(a):
    n=a.nrows()
    assert a.ncols()==n
    # Slice by rows to limit transient Python object counts.
    s=0
    for i in range(n):
        s+=sum(a[i,j]**2 for j in range(n))
    return sqrtup(F(int(s),S**4))

def scaled(a):
    assert abs(a).max()<2
    return np.rint(a*S).astype(np.int64)

def validate(a,sign,nu):
    n=len(a)
    val,v=np.linalg.eigh(a.astype(np.float64)/S)
    if nu is None:
        nu=scaled(np.maximum(val,0)).tolist()
    assert len(nu)==n and all(isinstance(x,int) and 0<=x<=S//2 for x in nu)
    tor=scaled(v)
    U=Z(tor.tolist())
    g=U.transpose()*U
    for i in range(n):g[i,i]-=S**2
    delta=dist(g)
    del g
    assert delta<F(1,10**9)
    # Measure the residual AV-V diag(nu) in the common integer scale S^2.
    w=Z(a.tolist())*U
    for i in range(n):
        for j,x in enumerate(nu):
            w[i,j]-=int(tor[i,j])*x
    res=dist(w)
    del w
    # The operator norm of A is bounded by the sum-of-squares norm.
    fsq=sum(int(x)**2 for row in a.tolist() for x in row)
    assert fsq*4<S*S
    # Correct U to an orthogonal matrix. ||A|| and ||diag|| both <=1/2.
    eps=(res+delta**2)/(1-delta)+F(n,S)
    print('reflection',sign,'size',n,'orth',decimal(delta,22,True),
          'resid',decimal(res,22,True),'diagonal error',decimal(eps,22,True),flush=True)
    return nu,eps

def study(m,d,trial=None):
    out={}
    proj=Galerkin(m,d)
    if trial is not None:
        assert trial['M']==m and trial['degree']==d and trial['scale']==S
    trace=total=cube=F(0)
    eps=KAPPA
    for sign in (1,-1):
        key='sign'+str(sign)
        den,pol=signed_kernel(sign)
        sq=norm_squared(den,pol)
        print('reflection',sign,'kernel squared',decimal(sq,24),decimal(sq,24,True),flush=True)
        total+=sq
        trace+=sum(F(v,den*(a+b+1)) for i in range(2)
                   for (a,b),v in pol[i][i].items())
        cube+=cubic(den,pol)
        a=proj.matrix(den,pol)
        out[key],err=validate(a,sign,None if trial is None else trial[key])
        eps+=err
        del a
    assert total<(F(1,2)-KAPPA)**2
    rel=total+2*KAPPA
    weights=sorted(out['sign1']+out['sign-1'],reverse=True)
    summ=F(sum(w*w for w in weights),S*S)
    assert summ<F(1,4)
    delta=rel-summ+2*eps*(1+eps)
    assert 0<eps<delta
    print('sum of squares',decimal(total-2*KAPPA,21),decimal(rel,21,True))
    print('diagonal squares',decimal(summ,21),decimal(summ,21,True))
    print('epsilon',decimal(eps,21,True),'defect',decimal(delta,21,True))
    print('leading trials',*(decimal(F(x,S),15) for x in weights[:12]))
    assert eps<F(1,10**9)
    cube_s=F(sum(x**3 for x in weights),S**3)
    delta3=cube+KAPPA-cube_s+3*eps
    assert delta3>0
    print('sum of cubes',decimal(cube-KAPPA,21),decimal(cube+KAPPA,21,True))
    print('diagonal cubes',decimal(cube_s,21),decimal(cube_s,21,True))
    print('defect3',decimal(delta3,21,True))
    print('trial trace 1',decimal(trace,25),decimal(trace,25,True))
    print('trial trace 2',decimal(total,25),decimal(total,25,True))
    print('trial trace 3',decimal(cube,25),decimal(cube,25,True))
    out.update(M=m,degree=d,scale=S)
    return out,eps,delta,delta3,trace,total,cube

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bins',type=int,default=32)
    parser.add_argument('--degree',type=int,default=1)
    parser.add_argument('--read',type=Path)
    parser.add_argument('--write',type=Path)
    args=parser.parse_args()
    ref=None if args.read is None else json.loads(args.read.read_bytes())
    m=args.bins if ref is None else ref['M']
    d=args.degree if ref is None else ref['degree']
    assert 4<=m<=2048 and 0<=d<=6
    out,eps,delta,delta3,tr,sq,cube=study(m,d,ref)
    if ref is not None:
        assert out==ref
    if args.write:args.write.write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='ascii')
    if ref is not None:
        bounds=json.loads(args.read.with_suffix('.bounds.json').read_bytes())
        assert eps<=F(bounds['epsilon']) and delta<=F(bounds['defect'])
        assert delta3<=F(bounds['defect3'])
        for i,x in enumerate((tr,sq,cube),1):
            assert abs(x-F(bounds['trace'+str(i)]))<F(1,10**24)
        assert F(bounds['epsilon'])<F(1,10**12)
        print('Stored error allowances hold.')
if __name__=='__main__':main()
