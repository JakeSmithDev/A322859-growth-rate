"""Finite marginal and variance comparison for growing a permutation."""
import argparse
import numpy as np

def grid(n):
    i,j=np.ogrid[:n,:n]
    s=2*j-i+n
    H=np.ones(3*n+1)
    B=np.ones(n)
    for it in range(600):
        W=H[s]
        A=n/(W@B)
        B=n/(A@W)
        m=A.mean()
        A/=m
        B*=m
        C=A[:,None]*B/n
        J=1/(1+np.bincount(s.ravel(),C.ravel(),minlength=len(H)))
        if abs(J-H).max()<2e-15:break
        H=J
    else:raise ArithmeticError('grid convergence')
    P=C*H[s]
    E=np.zeros((2*n,len(H)))
    E[i,s]=P
    E[n+j,s]=P
    err=max(abs(P.sum(dim)-1).max() for dim in (0,1))
    f=E[:n].sum(0)
    err=max(err,abs(f+H-1).max())
    assert err<1e-11 and f.max()<.5
    high=3*n-np.arange(n)
    low=2*np.arange(n)
    marks=H[high,None]*H[None,low]
    a=P*marks
    R=a.sum(axis=1)
    C=a.sum(axis=0)
    q=np.bincount(s.ravel(),a.ravel(),minlength=len(H))
    ell=np.zeros_like(q)
    ell[high]=R
    ell[low]=C
    v=np.r_[R,C]-E@(q+ell)
    L=np.eye(2*n)
    L[:n,n:]=P
    L[n:,:n]=P.T
    z=np.r_[np.ones(n),-np.ones(n)]
    L+=np.outer(z,z)/(2*n)-E@E.T
    sol=np.linalg.solve(L,v)
    err=max(err,abs(L@sol-v).max())
    w=a.sum()/n
    h=1/(A[-1]*B[-1])
    var=w-(v@sol+q@(q+2*ell))/n
    bound=np.sum(a*f[high,None]*f[None,low])/n
    assert var>=bound-1e-11
    psi=marks-(ell/H)[s]
    fit=sol[:n,None]+sol[None,n:]
    residual=psi-fit
    aux=np.bincount(s.ravel(),(P*residual).ravel(),minlength=len(H))
    check=P*(residual-aux[s])
    err=max(err,max(abs(check.sum(dim)).max() for dim in (0,1)))
    assert err<1e-11
    loss=(w-(P*marks**2).sum()/n-f@(ell**2/H)/n)
    other=loss+np.sum(check*residual)/n
    assert abs(var-other)<1e-11
    return w,h,w/h,var,bound,err

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--sizes',type=int,nargs='+',
                   default=[32,33,64,65,128,129,256,257,512,513,1024,1025,2048])
    o=p.parse_args()
    print('n w_n reciprocal_corner quotient variance lower_bound residual')
    for n in o.sizes:
        vals=grid(n)
        print(n,*['%.13f'%t for t in vals[:-1]],'%.2g'%vals[-1],flush=True)
    print('The quotient is the finite w divided by the finite reciprocal corner.')
    print('All grid checks passed including an independent square-form variance calculation.')

if __name__=='__main__':main()
