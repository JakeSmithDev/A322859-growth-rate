"""Numerical tests of the general slope and residue formulas, with NumPy.
These are convergence tests. No floating point result is a proof input.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='2'
from pathlib import Path
import math
import numpy as np
from numpy.polynomial.legendre import legvander,leggauss,legval
import argparse

def panels(u,v,d,q):
    # Use the variables r=v*x and z=u*y. On s=k+t, z=r+k+t.
    # Each r unit interval meets at most two z unit intervals.
    x,w=leggauss(q)
    x,w=(x+1)/2,w/2
    L=d+1
    n=(u+v)*L
    t=x[:,None]
    for k in range(-v,u):
        pieces=[]
        for i in range(v):
            for h in range(2):
                j=k+i+h
                if not (0<=j<u):continue
                a=1-t if h else 0
                length=t if h else 1-t
                r=a+length*x[None,:]
                z=r+t-h
                X=np.zeros((q,q,n))
                X[:,:,i*L:(i+1)*L]=legvander(2*r-1,d)
                X[:,:,(v+j)*L:(v+j+1)*L]=legvander(2*z-1,d)
                pieces.append((X,length*w/(u*v)))
        yield k+x,w,np.concatenate([x[0] for x in pieces],axis=1),np.hstack([x[1] for x in pieces])

class Problem:
    def __init__(self,u,v,d,q):
        self.u,self.v,self.d=u,v,d
        self.pieces=list(panels(u,v,d,q))
        self.linear=np.zeros((u+v)*(d+1))
        self.linear[::(d+1)]=np.r_[np.full(v,-1/v),np.full(u,-1/u)]
    def newton(self):
        a=np.zeros_like(self.linear)
        for it in range(20):
            val=-1+self.linear@a
            grad=self.linear.copy()
            hess=np.zeros((len(a),len(a)))
            samples=[]
            for s,w,X,E in self.pieces:
                q=E*np.exp(X@a)
                c=q.sum(axis=1)
                h=1/(1+c)
                p=q*h[:,None]
                H=np.einsum('ijk,ij->ik',X,p)
                val+=w@np.log1p(c)
                grad+=H.T@w
                A=X.reshape(-1,len(a))
                hess+=A.T@(A*(p*w[:,None]).reshape(-1,1))-H.T@(H*w[:,None])
                samples.append((s,w,H,h))
            if np.abs(grad).max()<3e-14:break
            # Remove one constant coordinate as gauge.
            a[1:]-=np.linalg.solve(hess[1:,1:],grad[1:])
        else:raise ArithmeticError('Newton')
        self.val=val
        self.hess=hess
        self.s,self.ws,self.H,self.h=[np.concatenate(t,axis=0) for t in zip(*samples)]
        self.a=a.reshape(-1,self.d+1)
        return self
    def factor(self,x,axis):
        panels=self.a[:self.v] if axis=='x' else self.a[self.v:]
        r=np.clip(np.array(x)*len(panels),0,len(panels))
        b=np.minimum(r.astype(int),len(panels)-1)
        # Keep every sample axis in its original order.
        return np.exp(legval(2*(r-b)-1,np.moveaxis(panels[b],-1,0),tensor=False))
    def response(self,axis):
        # D_i=<L,R> + <S_i L,(I-S_i S_i^*)^-1 S_i R>.
        # Full coordinate blocks of the Hessian give the Galerkin matrices.
        s=self.s
        u,v=self.u,self.v
        k=v*(self.d+1)
        if axis=='x':
            p=s/u
            q=(s+v)/u
            other='y'
            sl=slice(None,k)
        else:
            p=-s/v
            q=(u-s)/v
            other='x'
            sl=slice(k,None)
        left=(self.h*self.factor(0,axis)*self.factor(p,other))*((p>0)&(p<1))
        right=(self.h*self.factor(1,axis)*self.factor(q,other))*((q>0)&(q<1))
        z=self.H[:,sl].T
        l=z@(self.ws*left)
        r=z@(self.ws*right)
        return (self.ws*left)@right+l@np.linalg.solve(self.hess[sl,sl],r)
    def finite(self,n,det=False,details=False):
        u,v=self.u,self.v
        x=(np.arange(n)+.5)/n
        a,b=self.factor(x,'x'),self.factor(x,'y')
        i,j=np.indices((n,n),dtype=np.int32)
        s=u*j-v*i+v*n
        labels=(u+v)*n
        for _ in range(200):
            nu=np.outer(a,b)
            score=np.bincount(s.ravel(),nu.ravel(),minlength=labels)/n
            h=1/(1+score)
            V=h[s]
            aa=1/np.mean(V*b[None,:],axis=1)
            bb=1/np.mean(V*aa[:,None],axis=0)
            if max(abs(aa-a).max(),abs(bb-b).max())<4e-14:break
            a,b=aa,bb
        else:raise ArithmeticError('finite factors')
        # Evaluate the full dual. The board + vacancy mass is u+v by construction.
        val=-1+math.fsum(list(np.log1p(score))+list(-np.log(a))+list(-np.log(b)))/n
        if not det and not details:return val
        P=nu*V/n
        residual=max(abs(P.sum(axis=0)-1).max(),abs(P.sum(axis=1)-1).max())
        if residual>1e-12: raise ArithmeticError('grid residual')
        E=np.zeros((2*n,labels))
        E[i,s]=P
        E[n+j,s]=P
        if details:return val,None,P,E
        z=np.r_[np.ones(n),-np.ones(n)]/math.sqrt(2*n)
        M=np.eye(2*n)+np.outer(z,z)-E@E.T
        M[:n,n:]+=P
        M[n:,:n]+=P.T
        sign,ld=np.linalg.slogdet(M)
        if sign!=1:raise ArithmeticError('sign')
        return val,math.exp((math.log(2)-ld-np.sum(P*P))/2)

def residue(n,q):
    r=n%q
    return r*(q-r)/(2*q*q)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--max-grid',type=int,default=360)
    args=p.parse_args()
    for u,v in ((1,1),(2,1),(3,1),(3,2),(4,3),(5,2)):
        print('slope',u,v,flush=True)
        print(' d q V exp(V) Dx Dy')
        for d in (4,8,12,16):
            q=3*d+8
            t=Problem(u,v,d,q).newton()
            dx,dy=t.response('x'),t.response('y')
            print('%2d %2d % .15f %.15f %.12f %.12f'%(d,q,t.val,math.exp(t.val),dx,dy),flush=True)
        print('n n^2*(Vn-V) Cn')
        for n in [60,120,240,360,480,720]:
            if n>args.max_grid:break
            a,b=t.finite(n,True)
            print('%3d % .10f %.11f'%(n,n*n*(a-t.val),b),flush=True)
        if u*v==1:continue
        print('base max_abs_error_in_residue_differences')
        for n in [60,120,240,360,480,720]:
            if n>args.max_grid:break
            base=t.finite(n)
            diff=[]
            target=[]
            for k in range(u*v):
                l=n+k
                diff.append(l*l*(t.finite(l)-t.val)-n*n*(base-t.val))
                target.append(-dx*residue(k,u)-dy*residue(k,v))
            print('%3d %.9e'%(n,max(abs(x-y) for x,y in zip(diff,target))),flush=True)
        print('last actual  ',' '.join(f'{y:+.7f}' for y in diff))
        print('limit formula',' '.join(f'{y:+.7f}' for y in target),flush=True)

if __name__=='__main__':main()
