"""Exact endpoint quadrature for the second parity gap.
The grid has m sites per folded half-panel. A position has measure 1/(4m).
Each input is rounded directly from the rational polynomial to a multiple
of 2^-56. Matrix products and traces after this input step are exact.
"""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
from pathlib import Path
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from time import perf_counter
import argparse,json
import numpy as np
from flint import fmpz_mat as Mat
from degree_bound import physical
from mixed_response import data,read_t,raw,coeff
from certify import decimal,require
from quadrature_check import CHOSEN

S=2**56
def rounded(p,q):
    r=(p*S+q//2)//q
    if abs(r)>=2**62:raise ValueError('matrix input too large')
    return r

class Type:
    def __init__(self,kind,sign,panel,side,idx,m):
        self.kind,self.sign,self.panel,self.side=kind,sign,panel,side
        self.start=idx*m
        self.sel=slice(idx*m,(idx+1)*m)
        rep=panel if side==1 else ((1 if kind=='c' else 0)-panel)
        self.tag=kind if kind=='r' else kind+str(rep)
    def number(self,t,k):
        return t*self.side+(self.panel+int(self.side<0))*k

def values(seq,k):
    # A common integer denominator for values at all j/k on all panels.
    from math import lcm
    d=max(p.degree() for p in seq)
    m=lcm(*(int(p.denom()) for p in seq))
    den=m*k**d
    arr=[]
    for p in seq:
        v=[(m//int(p.denom()))*z*k**(d-i) for i,z in enumerate(coeff(p))]
        def horner(j):
            out=0
            for a in reversed(v):out=out*j+a
            return out
        arr.append([horner(j) for j in range(k+1)])
    return den,arr

def cell_trials(k):
    # Four incident weights g, g*t_L, g*t_R and g*(t_L*t_R+T)
    # before multiplying either first response by the row-group sign.
    (A,B,H),left,right=data()
    d,(a,b0,b1,h0,h1,h2)=values([A]+B+H,k)
    b=[b0,b1];h=[h0,h1,h2]
    e,R=values(left+right,k)
    f,V=values(read_t(raw('mixed.json')),k)
    den=d**3
    W=np.zeros((2,2,k+1,k+1,4),dtype=np.int64)
    for j in range(2):
        for x in range(k+1):
            for z in range(k+1):
                for top in ([0] if z<x else [1] if z>x else [0,1]):
                    nu=z-x+(1-top)*k
                    l=j+top
                    g=a[x]*b[j][z]*h[l][nu]
                    p=R[0][x]+R[1+l][nu]
                    q=R[4][x]+R[5+l][nu]
                    v=V[0][x]+V[j+1][z]+V[3+l][nu]
                    W[j,top,x,z]=[rounded(g,den),rounded(g*p,den*e),rounded(g*q,den*e),
                                    rounded(g*(p*q*f+v*e*e),den*e*e*f)]
    return W

class Inputs:
    def __init__(self,m,green,physical_kernels):
        self.m=m
        self.k=2*m
        self.w=4*m
        self.size=20*m
        self.site={}
        for kind in 'rcs':
            signs=(1,-1) if kind!='c' else (1,)
            for sign in signs:
                for p in {'r':[0],'c':[0,1],'s':[-1,0,1]}[kind]:
                    for side in (1,-1):
                        t=Type(kind,sign,p,side,len(self.site),m)
                        self.site[kind,sign,p,side]=t
        self.cells=cell_trials(self.k)
        self.raw=physical_kernels
        d=self.d=green['degree']
        self.scale=green['scale']*m**(2*d)
        self.evalmat=Mat([[j**i*m**(d-i) for i in range(d+1)] for j in range(m+1)])
        self.sets={}
    def table(self,a,b):
        tag='A' if 's' not in (a.kind,b.kind) else 'J' if a.kind==b.kind else 'U'
        parity=a.sign*b.sign if 'c' not in (a.kind,b.kind) else 1
        z=(tag,a.tag,b.tag,a.side*b.side,parity)
        if z not in self.sets:
            M=Mat(self.d+1,self.d+1)
            for (i,j),v in self.raw[z].items():M[i,j]=v
            tbl=np.zeros((self.m+1,self.m+1),dtype=np.int64)
            W=self.evalmat*M*self.evalmat.transpose()
            for i,r in enumerate(W.tolist()):
                tbl[i,i:]=[rounded(int(x),self.scale) for x in r[i:]]
            self.sets[z]=tbl
        return self.sets[z]
    def cell(self,x,z,dx,dz):
        # x,z measured in units 1/k. dx,dz are signed infinitesimal
        # displacements. dx=0 denotes an exact marked row at an endpoint.
        k=self.k
        ok=(x>=int(dx<0))&(x<=k-int(dx>0))&(z>=int(dz<0))&(z<=2*k-int(dz>0))
        j=(z>=k+int(dz<0)).astype(int)
        q=z-k*j
        top=(q>=x+int(dz<dx)).astype(int)
        return self.cells[j,top,x.clip(0,k),q.clip(0,k)]*ok[...,None]
    def arrays(self,dr):
        # The two free variables have perturbation ranks 1,2.
        m,k,N=self.m,self.k,self.size
        t=np.arange(m) if dr>0 else np.arange(1,m+1)
        x1=t[:,None]
        lt=x1<=t if dr>0 else x1<t
        L=np.zeros((N,N),dtype=np.int64)
        G,A0,A1,B2=[np.zeros_like(L) for i in range(4)]
        for a in self.site.values():
            for b in self.site.values():
                i,j=a.sel,b.sel
                L[i,j]=np.where(lt,self.table(a,b)[x1,t],self.table(b,a)[t,x1])
                if a.kind==b.kind:continue
                coords={a.kind:a.number(x1,k),b.kind:b.number(t,k)}
                shifts={a.kind:dr*a.side,b.kind:2*dr*b.side}
                if 'c' not in coords:
                    if a.sign!=b.sign:continue
                    coords['c']=coords['r']+coords['s']
                    shifts['c']=shifts['r']+shifts['s']
                if 'r' not in coords:
                    coords['r']=coords['c']-coords['s']
                    shifts['r']=shifts['c']-shifts['s']
                g=self.cell(coords['r'],coords['c'],shifts['r'],shifts['c'])
                parity=a.sign if a.kind!='c' else b.sign
                G[i,j]=g[:,:,0]
                A0[i,j]=g[:,:,1]*parity
                A1[i,j]=g[:,:,2]*parity
                B2[i,j]=g[:,:,3]
        return L,G,A0,A1,B2,t
    def column(self,mark,sign,t,dr):
        # L and the other response kernel at a fixed marked row.
        a=self.site['r',sign,0,1-2*mark]
        L=np.zeros(self.size,dtype=np.int64)
        A=np.zeros_like(L)
        for b in self.site.values():
            L[b.sel]=self.table(a,b)[0,t]
            if b.kind=='r' or b.kind=='s' and b.sign!=a.sign:continue
            x=np.array(mark*self.k)
            z=b.number(t,self.k)+(x if b.kind=='s' else 0)
            g=self.cell(x,z,0,dr*b.side)
            A[b.sel]=g[:,2-mark]*sign
        return L,A
    def sparse(self,mark,t,dr):
        # Edges on the column-score partial permutations at a marked row.
        # The CS kernel is taken from the side where that row is legal.
        out=[]
        for c in self.site.values():
            if c.kind!='c':continue
            z=c.number(t,self.k)
            g=self.cell(np.array(mark*self.k),z,0,dr*c.side)
            for sign in (1,-1):
                s=self.site['s',sign,c.panel-mark,c.side]
                i=c.start+np.arange(self.m);j=s.start+np.arange(self.m)
                interior=(2*mark-1)*c.side>0
                kernel=self.table(c,s) if interior else self.table(s,c)
                out.extend(zip(i,j,g[:,0]*sign,g[:,2-mark]*sign,kernel[t,t],(sign,)*self.m))
        return np.array(out,dtype=np.int64).T
    def corner(self,sa,sb):
        r0=self.site['r',sa,0,1]
        r1=self.site['r',sb,0,-1]
        return int(self.table(r0,r1)[0,0])


def dot(A,B):
    return int(np.sum(A.astype(object)*B.astype(object)))

def bilinear(v,M):
    # Kept as an integer throughout. No int64 multiplication of scaled inputs.
    c=Mat(1,len(v),v.tolist())
    return int((c*M*c.transpose())[0,0])

def inner(L,A,sparse,w,reverse):
    # D_h(i,j) = integral L(i,k)A_h(k,j) + (L U_h)(i,j).
    # The k variable has perturbation rank above those of i,j.
    M=Mat(L.tolist())*Mat(A.T.tolist())
    result=np.array(M.tolist(),dtype=object)
    src=L.T if reverse else L
    i,j,a,_,_,_=sparse
    for r,s,y in zip(i,j,a):
        result[:,r]+=src[:,s].astype(object)*(w*int(y))
        result[:,s]+=src[:,r].astype(object)*(w*int(y))
    return result

def contract(grid,dr):
    w=grid.w
    L,G,A0,A1,B2,t=grid.arrays(dr)
    H=S*w
    w2=w*w
    edge=[grid.sparse(h,t,dr) for h in (0,1)]
    rc=np.s_[:w,w:2*w]
    board=-F(dot(G[rc],B2[rc])+dot(A0[rc],A1[rc]),H**2)
    first=F(dot(L,B2),H**2)
    base=F(dot(A0,A1),H**2)
    for i,j,x,y,k,sg in edge:
        board-=F(2*dot(x,y),w*S**2)
        first+=F(2*dot(k,sg*y),w*S**2)
        base+=F(2*dot(x,y),w*S**2)
    def marked(h,A):
        val=F(0)
        M=Mat(A.tolist())
        i,j,x,y,k,sg=edge[h]
        for sign in (1,-1):
            l,a=grid.column(1-h,sign,t,dr)
            extra=int(np.sum(l[i].astype(object)*l[j].astype(object)*x.astype(object)))
            val+=sign*(F(2*dot(l,a),w*S**2)+F(bilinear(l,M)+2*w*extra,w2*S**3))
        return val
    da=marked(0,A0)
    db=marked(1,A1)
    dprod=-sum(F(a*b*grid.corner(a,b)**2,S**2) for a in (1,-1) for b in (1,-1))
    D0=inner(L,A0,edge[0],w,False)
    D1=inner(L,A1,edge[1],w,True)
    i,j,x,_,_,_=edge[1]
    mid=F(dot(D0,A1),H**3)+F(dot(D0[i,j]+D0[j,i],x),w2*S**3)
    bprod=-base-2*mid-F(dot(D0,D1.T),H**4)
    return [board,first,da,db,bprod,dprod]

def total(t):return (-2*t[0]+sum(t[1:]))/16
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--sizes',nargs='+',type=int,default=CHOSEN)
    opt=ap.parse_args()
    G=raw('green.json')
    phys=physical(G)
    print('scale',S)
    for m in opt.sizes:
        t0=perf_counter()
        grid=Inputs(m,G,phys)
        plus=contract(grid,1)
        minus=contract(grid,-1)
        z=[(a+b)/2 for a,b in zip(plus,minus)]
        den=16*2*(S*grid.w)**4
        ans=total(z)*den
        require(ans.denominator==1,'denominator')
        print('m',m,'terms',*(decimal(x,12) for x in z))
        print('result',m,ans.numerator,den,decimal(total(z),18),'seconds',round(perf_counter()-t0,3),flush=True)
if __name__=='__main__':main()
