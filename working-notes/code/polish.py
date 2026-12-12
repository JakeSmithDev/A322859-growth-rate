"""Large rational stationary-product trials for A322859. Needs python-flint.
Use edge.py or height_check.py to check a trial independently.
Only a proposal generator. Its speed of convergence is not an assumption.
"""
import argparse
import json
from pathlib import Path
import sys
import time
from flint import fmpz, fmpz_mat as Mat, fmpz_poly as Poly

X=Poly([0,1])
REV=1-X
def rev(u):
    return u(REV)

def convert_factory():
    """Power coefficients from a shifted cosine series and the reverse map."""
    cheb={0:Poly([1]),1:2*X-1}
    def T(d):
        if d not in cheb:
            cheb[d]=2*T(d//2)*T(d-d//2)-cheb[d%2]
        return cheb[d]
    def powers(c):
        n=len(c)
        if n==1:return Poly([c[0]])
        if n==2:return Poly([c[0]-c[1],2*c[1]])
        p=(n+1)//2
        # T_(p+j) = 2 T_p T_j - T_(p-j), including j=0.
        head=[c[j]-c[2*p-j] if 2*p-j<n else c[j] for j in range(p)]
        return powers(head)+T(p)*powers([c[p]]+[2*q for q in c[p+1:]])
    A=Poly([1,2,1])
    polys={}
    def lift(c):
        # sum c_i (1+x)^(2i) (4x)^(len(c)-1-i)
        n=len(c)
        if n==1:return Poly([c[0]])
        if n==2:return Poly([c[1],4*c[0]+2*c[1],c[1]])
        p=n//2
        if p not in polys:polys[p]=A**p
        lo=lift(c[:p]).left_shift(n-p)*(fmpz(1)<<(2*(n-p)))
        return lo+lift(c[p:])*polys[p]
    def cosine(u,d):
        # integer input, output rounded integer series.
        m=u.degree()
        if m<0:return [fmpz(0)]*(d+1)
        q=lift(u.coeffs())
        scale=fmpz(1)<<(2*m)
        return [((q[m+j]<<int(j>0))+(scale>>1))//scale for j in range(d+1)]
    return powers,cosine

def factor_tables(d):
    f=[fmpz(1)]
    for i in range(1,2*d+2):f.append(f[-1]*i)
    r=[fmpz(1)]*len(f)
    for i in range(2*d+1,0,-1):r[i-1]=r[i]*i
    return f,r

class Solve:
    def __init__(self,d,places):
        self.d=d
        self.laurent=False
        self.S=fmpz(10)**places
        self.f,self.r=factor_tables(d)
        self.powers,self.cosine=convert_factory()
    def initial(self,trial):
        unit=fmpz(trial['den'])
        d=self.d
        def start(key):
            q=[(fmpz(v)*self.S+unit//2)//unit for v in trial[key][:d+1]]
            return q+[fmpz(0)]*(d+1-len(q))
        return sum((start(key) for key in 'ABLM'),[])
    def corr(self,a,b_rev):
        # [a,b](1-t) with the second argument already reversed.
        f,r,S=self.f,self.r,self.S
        fact=lambda p:Poly([z*f[i] for i,z in enumerate(p.coeffs())])
        pr=(fact(a)*fact(b_rev)).coeffs()
        den=f[-1]*S
        return Poly([0]+[(z*r[i+1]+den//2)//den for i,z in enumerate(pr)])
    def scale_factors(self):
        # Normalize i! near its geometric mean. This is only for trial generation.
        # Approximate 2^(g-hi) i! to within one part in 2^(bitlength(S)+128).
        h=(self.f[self.d].bit_length()+self.d//2)//self.d
        g=max(h*i-v.bit_length() for i,v in enumerate(self.f[:self.d+1]))+160
        n=self.S.bit_length()+160
        M=2*(n+g+max(v.bit_length()-h*i for i,v in enumerate(self.f[:self.d+1])))+192
        def shift(x,t):
            return x<<t if t>=0 else x>>(-t)
        self.ff=[shift(v,n+g-h*i) for i,v in enumerate(self.f[:self.d+1])]
        self.rr=[(fmpz(1)<<(M-2*g+h*i))//(self.S*v) for i,v in enumerate(self.f[1:])]
        self.n,self.M=n,M
        self.corr=self.scaled_corr
    def scaled_corr(self,a,b_rev):
        n,M=self.n,self.M
        def fact(p):
            return Poly([(z*self.ff[i])>>n for i,z in enumerate(p.coeffs())])
        pr=(fact(a)*fact(b_rev)).coeffs()
        half=fmpz(1)<<(M-1)
        return Poly([0]+[(z*self.rr[i]+half)>>M for i,z in enumerate(pr)])

    def improve(self,A,y,*,double=False,even=False):
        S=self.S
        den=(2 if double else 1)*S**2
        t=A*(2*den-A*y)
        u=Poly([(z+den//2)//den for z in t.coeffs()])
        c=self.cosine(u,self.d)
        if even:
            for i in range(1,len(c),2):c[i]=fmpz(0)
        return c
    def update(self,coeff,A,y,*,double=False,even=False):
        if not self.laurent:
            return self.improve(A,y,double=double,even=even)
        d=self.d
        m=2*d+1
        def symmetric(v):
            return Poly(v[:0:-1]+[2*v[0]]+v[1:])
        # At z=exp(i theta), the symmetric representation multiplies
        # the cosine series by twice the centering power of z.
        q=symmetric(coeff)**2*symmetric(self.cosine(y,m))
        unit=(8 if double else 4)*self.S**2
        out=[]
        for j,v in enumerate(coeff):
            den=unit*(2 if j==0 else 1)
            a=2*v+(den//2-q[2*d+m+j])//den
            out.append(fmpz(0) if even and j%2 else a)
        return out
    def pieces(self,x):
        n=self.d+1
        return [x[j*n:(j+1)*n] for j in range(4)]
    def step(self,x):
        S=self.S
        coeff=self.pieces(x)
        A,B,L,H=map(self.powers,coeff)
        Lr=rev(L)
        temp=self.corr(B,Lr)+self.corr(H,rev(B))
        a=self.update(coeff[0],A,temp+rev(temp),double=True,even=True)
        A=self.powers(a)
        col=self.corr(A,H)+rev(self.corr(Lr,A))
        b=self.update(coeff[1],B,col)
        g=a[0]
        if g<=0:raise ArithmeticError('loss of positivity')
        a=[(u*S+g//2)//g for u in a]
        b=[(u*g+S//2)//S for u in b]
        A,B=map(self.powers,(a,b))
        l=self.update(coeff[2],L,2*S+self.corr(B,A),double=True)
        tm=self.corr(A,rev(B))
        h=self.update(coeff[3],H,2*S+tm+rev(tm),double=True,even=True)
        return a+b+l+h
    def write_trial(self,x,path):
        a,b,l,h=self.pieces(x)
        dl=self.S-sum(l[::2])+sum(l[1::2])
        dr=sum(h[::2])-sum(l)
        dub=lambda v:[int(2*z) for z in v]
        v=dub(l)
        v[0]+=int(dl+dr)
        v[1]+=int(dr-dl)
        data=dict(den=int(2*self.S),A=dub(a),B=dub(b),L=v,M=dub(h))
        path.write_text(json.dumps(data,indent=1)+'\n',encoding='ascii')

def extrapolate(states,residuals,bits):
    # Regularized simultaneous least squares with affine constraint.
    # Form a small exact system after chopping the low bits of the changes.
    m,n=len(residuals),len(residuals[0])
    shift=max(0,bits-400)
    D=Mat([[w>>shift for w in row] for row in residuals])
    G=D*D.transpose()
    for j in range(m):G[j,j]+=n
    q=G.solve(Mat(m,1,[1]*m)).entries()
    t=sum(q)
    if t<=0:raise ArithmeticError('nonpositive quadratic form')
    co=[v/t for v in q]
    D=fmpz(1)
    for v in co:D=D.lcm(v.q)
    c=[(D//v.q)*v.p for v in co]
    assert sum(c)==D
    # Round coefficients to 480 bits, retaining the sum exactly.
    den=fmpz(1)<<480
    c=[(u*den+D//2)//D for u in c]
    c[0]+=den-sum(c)
    z=Mat(1,m,c)*Mat(states)
    return [(v+(den>>1))>>480 for v in z.entries()]

def run(o):
    start=time.monotonic()
    from flint import ctx
    ctx.threads=o.threads
    solve=Solve(o.degree,o.digits)
    solve.laurent=o.laurent
    if getattr(o,'scaled',False):solve.scale_factors()
    x=solve.initial(json.loads(o.trial.read_text(encoding='ascii')))
    print('degree',o.degree,'decimal scale',o.digits,'batch',o.batch,flush=True)
    steps=0
    report=0
    for batch in range(o.limit):
        states,residuals=[],[]
        for i in range(o.batch):
            t=time.monotonic()
            y=solve.step(x)
            steps+=1
            v=[j-k for j,k in zip(y,x)]
            b=max(abs(u).bit_length() for u in v)
            if i==0 or o.times:
                print('step',steps,'max change bits',b,'elapsed seconds',round(time.monotonic()-start,3),
                      'cycle seconds',round(time.monotonic()-t,3),flush=True)
            if b<=o.stop:
                print('converged',steps,'max change bits',b,'seconds',round(time.monotonic()-start,3),flush=True)
                solve.write_trial(y,o.export)
                return
            if i==0:report=b
            states.append(y)
            residuals.append(v)
            x=y
        x=extrapolate(states,residuals,report)
        if o.interim:solve.write_trial(x,o.interim)
    raise ArithmeticError('trial did not converge within requested batch count')

def main():
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--degree',type=int,default=640)
    p.add_argument('--digits',type=int,default=560)
    p.add_argument('--trial',type=Path,default=Path('data/edge.json'))
    p.add_argument('--export',type=Path,required=True)
    p.add_argument('--interim',type=Path)
    p.add_argument('--batch',type=int,default=16)
    p.add_argument('--times',action='store_true')
    p.add_argument('--laurent',action='store_true')
    p.add_argument('--scaled',action='store_true')
    p.add_argument('--threads',type=int,default=1)
    p.add_argument('--limit',type=int,default=50)
    p.add_argument('--stop',type=int,default=25)
    o=p.parse_args()
    if not (o.degree>=32 and o.digits>=30 and 1<=o.batch<=100 and o.limit>0 and 1<=o.threads<=16):
        p.error('invalid parameters')
    run(o)

if __name__=='__main__':main()
