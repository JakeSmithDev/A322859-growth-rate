"""Enclose C(u,v) by finite integer arithmetic. See Section 42.
Uses python-flint for exact matrix products and determinants.
Run from the study root. For example: python code/prefactor.py --only 3,2
"""
import argparse
import io
import json
import math
from pathlib import Path
from contextlib import redirect_stdout
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from flint import fmpz_mat
from edge import powers
from rate_check import check
from certify import require,product,add,rev,exponential,decimal
from fredholm import (times,scale,plus,affine,sample,polynomial,reflect,
                      forward,transfer,lags,sqrt_interval)

def square(t):
    """Exact integral of the trial density squared via score panels."""
    u,v,S=t.u,t.v,t.base
    A,B,H=([[*product(p,p)] for p in map(powers,t.coeff[key])] for key in 'RCS')
    fact=[math.factorial(j) for j in range(4*t.degree+2)]
    F=fact[-1]
    def bracket(p,q):
        da=[a*fact[j] for j,a in enumerate(p)]
        db=[a*fact[j] for j,a in enumerate(rev(q))]
        z=product(da,db)
        return rev([0]+[a*(F//fact[j+1]) for j,a in enumerate(z)])
    L=[[0] for _ in H]
    for i,p in enumerate(A):
        for j,q in enumerate(B):
            idx=j-i+v
            L[idx]=add(L[idx],bracket(p,q))
            L[idx-1]=add(L[idx-1],rev(bracket(q,p)))
    z=[0]
    for p,q in zip(H,L):z=add(z,product(p,q))
    return sum(Q(x,j+1) for j,x in enumerate(z))/(S**6*u*v*F)

def ceil_sqrt(x,places=34):
    return sqrt_interval(x,x,places)[1]

def rounded(x,den):
    t=abs(x)*den
    v=(2*t.numerator+t.denominator)//(2*t.denominator)
    return v if x>=0 else -v

class Kernel:
    def __init__(self,trial,tol):
        self.u=u=trial['u']
        self.v=v=trial['v']
        self.cut={'R':(0,v),'C':(0,u),'S':(-v,u)}
        require(1<=v<=u and math.gcd(u,v)==1,'positive reduced coefficients')
        with redirect_stdout(io.StringIO()):
            gap=check(trial,return_gap=True)
        ref=trial['den']
        S=self.base=10**(tol+7)
        actual={k:[[Q(z,ref) for z in row] for row in trial[key]]
                for k,key in zip('RCS','ABH')}
        w=[max(sum(map(abs,row)) for row in actual[k]) for k in 'RCS']
        require(math.prod(w)<=8,'trial upper bound')
        for d in range(2,len(actual['R'][0])):
            compact={k:[[rounded(x,S) for x in row[:d+1]] for row in rows]
                     for k,rows in actual.items()}
            delta=[]
            for k,rows in actual.items():
                delta.append(max(sum(abs(x-(Q(a[i],S) if i<=d else 0)) for i,x in enumerate(row))
                             for a,row in zip(compact[k],rows)))
            a,b,h=w
            x,y,z=delta
            eta=ceil_sqrt(16*gap)+x*b*h+(a+x)*y*h+(a+x)*(b+y)*z
            if eta<Q(1,10**tol):break
        else:raise ValueError('increase trial degree')
        self.eta=eta
        self.coeff=compact
        self.degree=d
        self.b=2*d
        self.norm=4*u*v*S**3
        self.cache={}
        self.power={}
        for k,rows in compact.items():
            lo,hi=self.cut[k]
            for j,row in enumerate(rows):
                require(row==[x*(-1)**i for i,x in enumerate(rows[-1-j])],'inexact reflection')
                p=powers(row)
                require(all(x%2**i==0 for i,x in enumerate(p)),'power coefficients')
                self.power[k,j+lo]=[x//2**i for i,x in enumerate(p)]
    def val(self,k,axis,above):
        j=sample(axis,above)//8
        if not self.cut[k][0]<=j<self.cut[k][1]:return {}
        key=(k,axis,j)
        if key not in self.cache:
            self.cache[key]=polynomial(self.power[k,j],affine(axis,(-2*j,0,0)))
        return self.cache[key]
    def entry(self,i,j,mirror,above,mode):
        # Doubled coordinates (2vx,2uy,2s) are integer affine forms.
        a,b=i[0],j[0]
        g,w=self.base**3,{'R':self.u,'C':self.v,'S':self.u*self.v}[b]
        if a==b:return {(0,0):g*w} if mode=='all' and a!='S' else {}
        first=(2*i[1],1,0)
        second=(2*j[1],0,1)
        if mirror:second=reflect(second,2*sum(self.cut[b]))
        q={a:first,b:second}
        if 'S' not in q:q['S']=affine(q['C'],q['R'],-1)
        elif 'R' not in q:q['R']=affine(q['C'],q['S'],-1)
        else:q['C']=affine(q['R'],q['S'])
        x,y,s=(self.val(k,q[k],above) for k in 'RCS')
        if 'S' not in (a,b):
            return plus(scale(times(times(x,y),s),2*w),{(0,0):-w*g})
        r=self.u if 'R' in (a,b) else self.v
        require(w%r==0,'scale')
        return scale(times(times(x,y),s),2*(w//r))
    def matrices(self,mode,sign):
        keys={'all':'RCS','x':'RS','y':'CS'}[mode]
        types=[(k,j) for k in keys for j in range(*self.cut[k])]
        def block(i,j,above):
            return plus(self.entry(i,j,False,above,mode),
                        self.entry(i,j,True,above,mode),sign)
        M=[]
        for above in (True,False):
            data={(i,j):block(a,b,above) for i,a in enumerate(types)
                                           for j,b in enumerate(types)}
            require(all(max(p,q)<=self.b for val in data.values() for p,q in val),'bidegree')
            M.append(data)
        U,L=M
        return len(types),U,{ij:plus(L[ij],v,-1) for ij,v in U.items()}

def solve(t,mode,sign,lam,*,pilot=False):
    d,U,V=t.matrices(mode,sign)
    b=t.b
    N=d*(b+1)
    den=t.norm
    def size(poly):
        return Q(sum(abs(x) for p in poly.values() for x in p.values()),den)
    w,nu=size(U),size(V)
    prec=10**(55 if t.u==1 and not pilot else 32)
    l=lags(V,d)
    topv=max((a+b+1 for p in V.values() for a,b in p),default=0)
    extras=(150,200,275) if t.u==1 else (26,44,72,110,165)
    for extra in ((125,) if pilot else extras):
        deg=b+extra
        M=deg+topv
        A,F=transfer(l,d,den,deg,M)
        Y=forward(A,d,N,F,deg,prec)
        y=Q(sum(abs(int(z)) for row in Y for z in row),prec)
        Z=fmpz_mat(Y)
        E=(fmpz_mat(A)*Z).tolist()
        del A
        for i,row in enumerate(Y):
            for j,x in enumerate(row):
                E[i][j]+=F*(x-(prec if i==j else 0))
        err=Q(sum(abs(int(x)) for row in E for x in row),F*prec)*w
        del E
        if pilot:
            print('u v mode sign solve precision',t.u,t.v,mode,sign,deg,32)
            print('residual product >=',decimal(err,25),'required <=',decimal(lam,25))
            require(err>lam,'pilot no longer fails')
            return
        if err<=lam:break
    else:raise ValueError(('residual',t.u,t.v,mode,sign,float(err)))
    L=math.lcm(*range(1,deg+b+2))
    div=[0]+[L//i for i in range(1,deg+b+2)]
    B=[[0]*((deg+1)*d) for _ in range(N)]
    for (i,j),p in U.items():
        for (a,c),x in p.items():
            row=B[a*d+i]
            for k in range(deg+1):row[k*d+j]+=x*div[k+c+1]
    P=fmpz_mat(B)*Z
    del B,Y,Z
    div=den*L*prec
    # We can round the small determinant entries before computing it.
    # eta here is a bound on the norm of its inverse, not a residual.
    eta=1+24*t.u*(1+nu)*w*y
    L=1
    while 2*N*N*eta>L*lam:L*=10
    for i in range(N):
        P[i,i]+=div
    rows=P.tolist()
    del P
    mat=[[(int(x)*L+div//2)//div for x in row] for row in rows]
    determinant=Q(int(fmpz_mat(mat).det()),L**N)
    require(determinant>0,'determinant sign')
    print('block',mode,sign,'order',N,'solve',deg,'resid*W<=',decimal(err,20,True),
          'rounding',len(str(L))-1,'det>=',decimal(determinant,19))
    return (Q(decimal(determinant,36)),Q(decimal(determinant,36,True)))

def run(trial,tol):
    t=Kernel(trial,tol)
    u,v=t.u,t.v
    require(t.eta<Q(1,10**6),'trial quality')
    I=square(t)
    require(Q(99,100)<I<Q(109,100),'squared norm')
    print('pair',u,v,'degree',t.degree,'eta<=',decimal(t.eta,tol+4,True),
          'square<=',decimal(I,19,True))
    a=b=Q(1)
    lam=Q(1,10**(tol+3)*u**2)
    for mode,mult in [('all',1),('x',u-1),('y',v-1)]:
        if not mult:continue
        for sign in (1,-1):
            x,y=solve(t,mode,sign,lam)
            a*=x**mult
            b*=y**mult
    error=47*t.eta+(24*u+1)*(u+v-1)*lam
    l,h=sqrt_interval(2/b,2/a,36)
    l*=exponential(-I/2-error)[0]
    h*=exponential(-I/2+error)[1]
    print('C',u,v,'[{}, {}]'.format(decimal(l,16),decimal(h,16,True)),
          'log error allowance <=',decimal(error,19,True))
    return l,h

def task(job):
    stream=io.StringIO()
    t,q=job
    with redirect_stdout(stream):
        l,h=run(t,q)
    return stream.getvalue(),t['u'],t['v'],l,h

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--file',type=Path,default=Path(__file__).resolve().parents[1]/'data'/'rates.json')
    p.add_argument('--only',nargs='+',help='e.g. 1,1 3,2')
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--pilot',action='store_true',help='recheck the rejected ordinary-diagonal cutoff')
    p.add_argument('--tol',type=int,default=9,help='L2 error at most 10^-tol')
    a=p.parse_args()
    trials=json.loads(a.file.read_text(encoding='ascii'))
    if a.pilot:
        t,=[x for x in trials if x['u']==x['v']==1]
        solve(Kernel(t,9),'all',1,Q(1,10**12),pilot=True)
        return
    if a.only:
        req={tuple(map(int,k.split(','))) for k in a.only}
        trials=[t for t in trials if (t['u'],t['v']) in req]
        require(len(trials)==len(req),'missing coefficient pair')
    with ProcessPoolExecutor(max_workers=a.workers) as pool:
        for out,u,v,l,h in pool.map(task,[(t,a.tol) for t in trials]):
            print(out,end='',flush=True)
    print('All prefactor checks passed for',len(trials),'pairs.')

if __name__=='__main__':main()
