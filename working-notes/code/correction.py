"""Evaluate the common 1/n coefficient independently of a(n).
Pure Python+NumPy is enough for modest grids. For the larger grids,
compile correction.c as a shared library and pass --lib <path>.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='3'
import numpy as np
import math
import argparse
import ctypes as ct
import concurrent.futures as cf
from pathlib import Path
import json
from fractions import Fraction
from certify import cheb
from loops import shape,V
from spectral import weights,solve

def endpoints():
    base=Path(__file__).resolve().parents[1]/'data'
    W=json.loads((base/'refined.json').read_text(encoding='ascii'))
    R=json.loads((base/'parity.json').read_text(encoding='ascii'))
    A,B=[cheb(W[k],W['den']) for k in 'AB']
    # The argument of the left B panel is twice the column coordinate.
    d0=-(A[1]/A[0]+2*B[1]/B[0])/12
    Y=[Fraction(sum((-1)**i*x for i,x in enumerate(R[k]['U'])),R['den'])
       for k in ['even','odd']]
    return float(d0),float(d0-Y[0]/8),float(d0-Y[1]/8)

def compiled_pairs(lib,threads,n,p,M,U,G,Q,S,slope=None):
    vectors=[np.ascontiguousarray(x,dtype=np.float64) for x in (p,M,U,G,Q,S)]
    extra=() if slope is None else tuple(slope)
    fn=lib.pair_terms_slope if extra else lib.pair_terms
    fn.restype=None
    fn.argtypes=[ct.c_int]*(3+len(extra))+[ct.c_void_p]*7
    q=np.empty((n,3),np.float64)
    step=max(1,n//(threads*6))
    def part(a):
        fn(n,a,min(a+step,n),*extra,*[x.ctypes.data for x in vectors],q.ctypes.data)
    with cf.ThreadPoolExecutor(max_workers=threads) as pool:
        list(pool.map(part,range(0,n,step)))
    return q.sum(axis=0)

def reference_pairs(n,p,M,U,G,Q,S,slope=None):
    # Use an explicit two-end incidence matrix and one-hot score array.
    a,b=np.indices((n,n)).reshape(2,-1)
    c=np.eye(2*n)[a]+np.eye(2*n)[n+b]
    u,v=slope or (2,1)
    e=np.eye((u+v)*n)[u*b+v*(n-a)]
    W=c@U@e.T
    y=c@G@c.T
    x=e@M@e.T
    q=c@Q@c.T
    t=(S[np.ix_(a,a)]*((b[:,None]==b)+(S[np.ix_(n+b,n+b)]))+
       S[np.ix_(n+b,n+b)]*(a[:,None]==a)+
       S[np.ix_(a,n+b)]*S[np.ix_(n+b,a)])
    h=x+W+W.T
    w=p.reshape(-1)
    u2=w@(y*(W*W.T+y*h/2+y*y/6))@w
    b2=w@(q*(W*W.T+y*h+y*y/2))@w
    t2=w@(t*(h+y))@w/2
    return np.array([u2,b2,t2])

def coefficient(n,A,B,lib=None,threads=12,slope=None,inputs=None):
    u,v=slope or (2,1)
    if inputs is None and (u,v)!=(2,1):raise ValueError("supply finite arrays for this slope")
    Vn,Cn,p,E=shape(n,A,B,details=True) if inputs is None else inputs
    J0=np.ones_like(p)/n
    K=np.block([[np.zeros_like(p),p-J0],[(p-J0).T,np.zeros_like(p)]])
    R=np.linalg.inv(np.eye(2*n)+K)
    S=R-np.eye(2*n)
    z=np.r_[np.ones(n),-np.ones(n)]/math.sqrt(2*n)
    Q=R-np.outer(z,z)-np.ones_like(R)/(4*n)
    F=-Q@E
    D=-E.T@F
    M=np.linalg.inv(np.eye((u+v)*n)-D)
    J=M-np.eye((u+v)*n)
    U=F@M
    G=U@F.T
    bnorm=(p*p).sum()
    d=np.r_[(p*p).sum(axis=1),(p*p).sum(axis=0)]
    gam=-S
    diag=np.diag(gam)+d
    q1=-np.trace(gam)/2-bnorm
    q2=(gam*gam).sum()/2-bnorm
    cube=(gam**3).sum()+2*(2*p**3-3*gam[:n,n:]*p**2).sum()
    mu0=n*(-.75*(diag@diag)+.5*(diag@gam@diag)+cube/3)+.5*(q2+q1*q1)
    j=np.diag(J)
    g1=n*(-.75*(j@j)-.5*(j@J@j)-(J**3).sum()/3)
    i,jj=np.indices((n,n))
    s=u*jj+v*(n-i)
    W=U[i,s]+U[n+jj,s]
    H=G[:n,n:]*2+np.diag(G)[:n,None]+np.diag(G)[None,n:]
    m=W+H/2
    alpha=-p*(S[:n,n:]+p)
    inc=lambda x:np.r_[x.sum(axis=1),x.sum(axis=0)]
    byscore=lambda x:np.bincount(s.ravel(),x.ravel(),minlength=(u+v)*n)
    bar=inc(p*m)
    beta=byscore(alpha-.5*p*H)+F.T@(inc(alpha)-bar)
    mean=-beta@M@j
    third=0.
    for a in range(n):
        w=U[a]+U[n:]
        third+=np.sum(p[a,:]*np.sum(w*w*(M[s[a]]+w/3),axis=1))
    if lib is None:
        if n>40:raise ValueError('use --lib for large grids')
        pairs=reference_pairs(n,p,M,U,G,Q,S,slope)
    else:
        pairs=compiled_pairs(lib,threads,n,p,M,U,G,Q,S,slope)
        if n<=24:
            ref=reference_pairs(n,p,M,U,G,Q,S,slope)
            if not np.allclose(ref,pairs,rtol=1e-10,atol=5e-14):
                raise ArithmeticError((ref,pairs))
    wvar,bvar,tvar=pairs
    quad=-(alpha*m).sum()+inc(alpha)@Q@bar-tvar
    raw4=.25*(d@d)
    u4=(p*(W*H/2+H*H/8)).sum()-.5*(bvar+bar@Q@bar)
    square=-.5*(beta@M@beta+wvar)
    pieces=np.array([mu0,g1,n*mean,n*third,n*quad,n*raw4,n*u4,n*square])
    return Vn,Cn,pieces

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--lib',type=Path)
    parser.add_argument('--threads',type=int,default=12)
    parser.add_argument('--sizes',nargs='+',type=int,default=[8,15,16,23,24,31,32])
    o=parser.parse_args()
    lib=ct.CDLL(str(o.lib.resolve())) if o.lib else None
    A,B,_=weights(16,solve(16,48)[0])
    d0,de,do=endpoints()
    print('d0, even grid term, odd grid term, difference')
    print(' '.join('%.13f'%x for x in (d0,de,do,de-do)))
    print('n n^2(Vn-V) mu0 g1 mean third quad raw4 u4 square gamma c_even c_odd')
    for n in o.sizes:
        v,Cn,u=coefficient(n,A,B,lib,o.threads)
        val=u.sum()
        print(n,' '.join('%+.11f'%x for x in (n*n*(v-V),*u,val,de+val,do+val)),flush=True)
if __name__=='__main__':main()
