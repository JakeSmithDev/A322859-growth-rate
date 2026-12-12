"""The auxiliary lattice for validating the first correction.

This mesh has two row layers, m abscissae each, and 2m column
abscissae. It is a quadrature rule, not the finite board optimizer.
Kernel evaluation uses integer matrix products and rational rounding.
"""
from pathlib import Path
import os
os.environ['OPENBLAS_NUM_THREADS']='2'
from fractions import Fraction as F
import functools
import json
import numpy as np
from flint import fmpz_mat
from green import ROOT,types
from degree_bound import physical
from fredholm import Trial
from certify import require

BITS=56
ONE=1<<BITS

def centered_profile(source,m):
    # Samples approached with x,z translated by (1,3)*infinitesimal.
    d=source.m//2
    den=source.base*m**d
    def numbers(name):
        vals=[int(v*source.base) for v in source.q[name]]
        require(all(F(a,source.base)==v for a,v in zip(vals,source.q[name])),'polynomial scale')
        def value(k):
            return sum(a*k**i*m**(d-i) for i,a in enumerate(vals))
        return [value(k) for k in range(m+1)]
    A,B,L,M=[numbers(tag) for tag in 'ABLM']
    H=L[:-1]+M[:-1]+L[:0:-1]
    Y=B[:-1]+B[:0:-1]
    D=den**3
    h=D//2
    x=np.array([[(A[i]*Y[j]*H[m+j-i]*ONE+h)//D for j in range(2*m)]
                for i in range(m)],dtype=np.int64)
    return np.ascontiguousarray(np.vstack([x,x]))

class Grid:
    def __init__(self,m,source,raw):
        require(m%2==0 and m>=2,'even step count')
        self.m=m
        self.n=2*m
        self.g=centered_profile(source,m)
        self.degree=d=raw['degree']
        h=m//2
        # Physical coefficient arrays already have the parity and
        # reflection combinations, and no column measure factor.
        self.scale=raw['scale']*h**(2*d)
        self.sites=[]
        self.flat={}
        self.tri={}
        self.points=fmpz_mat([[k**i*h**(d-i) for i in range(d+1)] for k in range(h+1)])
        self.polys=physical(raw)
        self.cache={}
        self.start('r',m,2,0,1,0)
        self.start('c',2*m,1,0,3,self.n)
        self.start('s',3*m,2,-1,2,2*self.n)
        self.S=self.assemble('S',False,False)
        self.G=self.assemble('G',False,False)
        self.J=self.assemble('J',True,True)
        self.U=self.assemble('U',False,True)
        # Continuous blocks may have a negligible discrepancy in their
        # separate trial limits on an unresolved tie. They are sampled
        # with a consistent transpose rule.
        for v in [self.S,self.G,self.J]:
            require(np.array_equal(v,v.T),'sample symmetry')
        for A,lo,hi in [(self.g,0,1.3),(self.S,-.45,.45),(self.G,-2,2),
                        (self.J,-1.7,1.7),(self.U,-2.2,2.2)]:
            require(lo*ONE<int(A.min())<=int(A.max())<hi*ONE,'sample bound')
        self.cache.clear()
    def start(self,kind,width,layers,from_panel,delta,offset):
        m=self.m
        for layer in range(layers):
            for j in range(width//m):
                for b in (0,1):
                    p=j+from_panel
                    if b:p=(0 if kind!='c' else 1)-p
                    a=offset+layer*width+j*m+b*(m//2)
                    t=np.arange(m//2) if not b else np.arange(m//2,0,-1)
                    key=kind if kind=='r' else kind+str(p)
                    self.sites.append((kind=='s',a,key,1-2*b,1-2*layer,t,(1-2*b)*delta))
    def table(self,tag,x,y,mirror,parity):
        k=tag,x,y,mirror,parity
        p=self.polys[k]
        if 'c' in x or 'c' in y or tag=='S':
            require(p==self.polys[tag,x,y,mirror,1],'parity')
            k=tag,x,y,mirror,1
        if k in self.cache:return self.cache[k]
        D=self.degree+1
        A=fmpz_mat(D,D)
        for (a,b),v in p.items():A[a,b]=v
        B=self.points*A*self.points.transpose()
        den=self.scale
        # Only the upper triangle is used. Outside it the extension
        # can be large, so do not convert that part to 64-bit.
        h=self.m//2
        result=np.zeros((h+1,h+1),dtype=np.int64)
        for i,row in enumerate(B.tolist()):
            result[i,i:]=[(int(v)*ONE+den//2)//den for v in row[i:]]
        self.cache[k]=result
        return result
    def assemble(self,tag,ar,ac):
        n,m=self.n,self.m
        mat=np.zeros(((2+ar)*n,(2+ac)*n),dtype=np.int64)
        for sr,i,x,b,e,t,pt in self.sites:
            if sr!=ar:continue
            for sc,j,y,c,f,w,pw in self.sites:
                if sc!=ac:continue
                upper=self.table(tag,x,y,b*c,e*f)
                lower=self.table(tag,y,x,b*c,e*f)
                lt=(t[:,None]<w) if (pt,i)>(pw,j) else (t[:,None]<=w)
                v=np.where(lt,upper[t[:,None],w],lower[w,t[:,None]])
                u0,v0=i-sr*2*n,j-sc*2*n
                mat[u0:u0+m//2,v0:v0+m//2]=v
        return mat

def score_ids(m):
    i,j=np.indices((2*m,2*m))
    return (i//m)*3*m+m+j-i%m

def unpack(grid):
    # For the small numerical checks only.
    return [v.astype(float)/ONE for v in (grid.g,grid.S,grid.G,grid.J,grid.U)]

def reference(g,S,G,J,U,s):
    # Direct evaluation of the exact contraction identities on a small grid
    # in doubles. One normalized integral per vertex and two per cell.
    n=len(g)
    a,b=np.indices(g.shape)
    b+=n
    D=np.diag(S)
    j=np.diag(J)
    y=np.diag(G)[a]+np.diag(G)[b]+2*G[a,b]
    u=U[a,s]+U[b,s]
    m=u+y/2
    h=S[a,b]+g+m
    loc1=-.25*((D@D)+(j@j))/n
    loc2=(.25*(S*S).sum()-(S**3).sum()/3-(J**3).sum()/3)/n**2
    loc3=(g*(g*((D[a]+D[b]-1)/2+4*g/3+2*S[a,b])+u*u+
             (S[a,b]+g)*m+u*y/2+y*y/8)).mean()
    loc4=0.
    for i in range(n):
        t=U[i]+U[n:]
        loc4+=np.sum(g[i,:,None]*t*t*(J[s[i]]+t/3))/n**3
    z=g*h
    tau1=np.r_[z.sum(axis=1),z.sum(axis=0)]/n
    tau2=np.bincount(s.ravel(),weights=z.ravel(),minlength=3*n)/n
    tau=-.5*((tau1@tau1+tau2@tau2)/n+
               (tau1@(S+G-.25)@tau1+tau2@J@tau2+2*(tau1@U@tau2))/n**2)
    total=np.zeros(3)
    for i,k,t,p in zip(a.flat,b.flat,s.flat,g.flat):
        y=G[i,a]+G[k,a]+G[i,b]+G[k,b]
        u=U[i,s]+U[k,s]
        w=U[a,t]+U[b,t]
        q=S[i,a]+S[k,a]+S[i,b]+S[k,b]-1
        dd=S[i,a]*S[k,b]+S[i,b]*S[k,a]
        z=J[t,s]+u+w
        f0=y*(u*w+y*z/2+y*y/6)+q*(u*w+y*z+y*y/2)+dd*(z+y)
        f1=(i==a)*(u*w+y*z+y*y/2+S[k,b]*(z+y))
        f1+=(k==b)*(u*w+y*z+y*y/2+S[i,a]*(z+y))
        f1+=(t==s)*(y*y/2+q*y+dd)
        f2=((i==a)&(k==b))*(2*y+S[i,a]+S[k,b])
        total-=.5*np.array([(g*v).sum() for v in [f0,f1,f2]])*p
    total/=np.array([n**4,n**3,n**2])
    return np.r_[loc1,loc2,loc3,loc4,tau,total]

def finite(n):
    # The algebraic reduction must also hold exactly on the original board
    # with the finite inverses of Section 23, up to rounding.
    from correction import coefficient
    from loops import shape
    from spectral import weights,solve
    A,B,_=weights(16,solve(16,48)[0])
    exact=coefficient(n,A,B)[-1].sum()
    v,c,p,E=shape(n,A,B,details=True)
    a,b=np.indices((n,n))
    s=n+2*b-a
    H=np.block([[np.eye(n),p],[p.T,np.eye(n)]])
    z=np.r_[np.ones(n),-np.ones(n)]/(2*n)**.5
    K=H+np.outer(z,z)
    L=np.linalg.inv(np.block([[K,E],[E.T,np.eye(3*n)]]))-np.eye(5*n)
    S=np.linalg.inv(K-.5/n)-np.eye(2*n)
    G=L[:2*n,:2*n]-S+.25/n
    J=L[2*n:,2*n:]
    U=L[:2*n,2*n:]
    val=reference(n*p,n*S,n*G,n*J,n*U,s)
    return exact,val

def samples():
    source=Trial(ROOT/'data/refined.json')
    raw=json.loads((ROOT/'data/green.json').read_text(encoding='ascii'))
    return source,raw

if __name__=='__main__':
    for n in [8,11,14,16,24]:
        true,test=finite(n)
        print('finite',n,'original %.13f reformulated %.13f difference %.2g'%(true,test.sum(),true-test.sum()))
        require(abs(true-test.sum())<1.e-11,'finite identity')
    trial=samples()
    for m in [4,8,12,16,24]:
        grid=Grid(m,*trial)
        terms=reference(*unpack(grid),score_ids(m))
        print('auxiliary',m,'gamma %.13f'%terms.sum(),' '.join('%.9f'%x for x in terms),flush=True)
