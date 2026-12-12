"""Mixed derivative at two endpoint rows. Dense finite matrices for testing.
No floating-point calculation in this script is used as a proof input.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='2'
import numpy as np
import math
import argparse

def board(n,k=0):
    if n%2!=k%2 or abs(k)>=n:raise ValueError('imbalance')
    a=(n+k)//2
    b=n-a
    r=np.r_[np.arange(a),np.arange(b)]
    i,j=np.indices((n,n))
    s=j-r[:,None]+np.where(i<a,a,n+a+b)
    return i,n+j,2*n+s
def fit(n,site,mu):
    i,j,s=site
    a=np.ones(n); b=a.copy()
    size=5*n
    def vacancy(a,b):
        mass=np.outer(a*mu,b)/n
        t=np.bincount(s.ravel(),mass.ravel(),minlength=size)
        return 1/(1+t[2*n:])
    for _ in range(400):
        h=vacancy(a,b)
        w=h[s-2*n]
        aa=n/(w@b)
        bb=n/(w.T@(aa*mu))
        err=max(abs(aa-a).max(),abs(bb-b).max())
        a,b=aa,bb
        if err<1e-14:break
    else:raise ArithmeticError('solver')
    p=np.outer(a,b)*w/n
    if max(abs(p.sum(axis=1)-1).max(),abs(mu@p-1).max())>3e-14:raise ArithmeticError('marginals')
    return p,h
def edges(site,v,cs=None,jonly=False):
    i,j,s=site
    n=len(i)
    q=np.zeros((5*n,5*n))
    if not jonly:
        q[i,j]=q[j,i]=v
        q[i,s]=q[s,i]=v
    q[j,s]=q[s,j]=v if cs is None else cs
    return q
def incidence(site,z,cols=False):
    i,j,s=site
    n=len(i)
    return np.r_[np.zeros(n) if cols else z.sum(axis=1),z.sum(axis=0),
                 np.bincount(s.ravel(),z.ravel(),minlength=5*n)[2*n:]]
def atcell(site,v):
    i,j,s=site
    return v[i]+v[j]+v[s]
def Kbase(site,p,mu):
    n=len(p)
    z=np.r_[np.ones(n),-np.ones(n),np.zeros(3*n)]/math.sqrt(2*n)
    return edges(site,p,p*mu[:,None])+np.outer(z,z)
def value(n,site,mu):
    p,h=fit(n,site,mu)
    ds=np.r_[mu,np.ones(4*n)]
    k=Kbase(site,p,mu)
    sn,ld=np.linalg.slogdet(np.eye(5*n)+k*ds[None,:])
    if sn!=1:raise ArithmeticError('nonpositive')
    return .5*(math.log(2)-ld-np.sum((p*mu[:,None])**2))

def directions(n):
    m=n//2
    l=np.zeros(n); l[0]=n;l[m]=-n
    r=np.zeros(n); r[m-1]=n;r[-1]=-n
    return l,r

def mixed(n,site,p,h,N):
    l,r=directions(n)
    a=-N@incidence(site,l[:,None]*p,True)
    b=-N@incidence(site,r[:,None]*p,True)
    ta,tb=atcell(site,a),atcell(site,b)
    q=incidence(site,p*ta*tb)+incidence(site,p*(l[:,None]*tb+r[:,None]*ta),True)
    q[2*n:]+=h*a[2*n:]*b[2*n:]
    pair=-N@q
    tt=atcell(site,pair)
    def first(d,u):
        return edges(site,p*u,p*(u+d[:,None]))
    Ba=first(l,ta);Bb=first(r,tb)
    S=edges(site,p*(ta*tb+tt),p*(ta*tb+tt+l[:,None]*tb+r[:,None]*ta))
    board_weight=-np.sum(p*p*(2*(ta*tb+l[:,None]*tb+r[:,None]*ta)+tt))
    single=np.sum(N*S)
    ndl=N[:,:n]*l[None,:]; ndr=N[:,:n]*r[None,:]
    ia=np.nonzero(l)[0]
    ib=np.nonzero(r)[0]
    da=np.sum((N[:,ib].T@Ba)*ndr[:,ib].T)
    db=np.sum((N[:,ia].T@Bb)*ndl[:,ia].T)
    bprod=-np.sum((N@Ba).T*(N@Bb))
    dprod=-np.sum(ndl[:n,:].T*ndr[:n,:])
    parts=np.array([board_weight,single,da,db,bprod,dprod])
    return -(board_weight-.5*sum(parts[1:]))/8,parts
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--sizes',type=int,nargs='+',default=[8,16,32,64,128,256])
    args=ap.parse_args()
    print('n   inferred gap   [board, single trace, left, right, products B, D]  shift check')
    for n in args.sizes:
        site=board(n)
        p,h=fit(n,site,np.ones(n))
        k=Kbase(site,p,np.ones(n))
        N=np.linalg.inv(np.eye(5*n)+k)
        ans,parts=mixed(n,site,p,h,N)
        def v(k):return value(n,board(n,k),np.ones(n))
        step=-n*n*(v(4)-2*v(2)+v(0))/8
        print(n,'%.12f'%ans,' '.join('%+.11f'%x for x in parts),'%.12f'%step,flush=True)
        if n<=32:
            a,b=directions(n)
            for h0 in [.1,.02,.004]:
                p0=h0/n
                phi=lambda x,y:value(n,site,1+p0*(x*a+y*b))
                approx=-sum(x*y*phi(x,y) for x in (-1,1) for y in (-1,1))/(32*p0*p0)
                print('  four values step %.1e derivative gap %.12f diff %.2e'%(p0,approx,approx-ans))
if __name__=='__main__':main()
