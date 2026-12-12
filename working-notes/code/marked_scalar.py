"""Small-grid check of the six contractions in (187)-(190).

Compute by scalar loops, evaluating rational polynomials in physical coordinates
instead of building integer tables.  The only common inputs are the polynomial
data, degree_bound.physical and the decoding of the response polynomials.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from flint import fmpq as Q
from mixed_response import data,raw,read_t
from degree_bound import physical
from certify import require,decimal
import marked_grid as fast

def direct(m,dr,polys,den):
    (A,B,H),l,r=data()
    u=read_t(raw('mixed.json'))
    units=2*m
    scale=2**56
    w=4*m
    def rnd(f):
        n,d=int(f.numerator),int(f.denominator)
        return (2*n*scale+d)//(2*d)
    @lru_cache(None)
    def cell(x,z,dx,dz):
        # Coordinates in 1/(2m), with signed infinitesimals for ties.
        def panel(x,d):
            q,y=divmod(x,units)
            if y==0 and d<0:return q-1,Q(1)
            return q,Q(y,units)
        if not (0<=x<=units and not (x==0 and dx<0 or x==units and dx>0)):
            return 0,0,0,0
        Z,t=panel(z,dz)
        if Z<0 or Z>=2:return 0,0,0,0
        S,v=panel(z-x,dz-dx)
        p=Q(x,units)
        g=A(p)*B[Z](t)*H[S+1](v)
        ta=l[0](p)+l[S+2](v)
        tb=r[0](p)+r[S+2](v)
        ab=u[0](p)+u[1+Z](t)+u[4+S](v)
        return rnd(g),rnd(g*ta),rnd(g*tb),rnd(g*(ta*tb+ab))
    # Each vertex is (type, group, physical numerator, physical side).
    # The displacement is the *rank* times the physical side times dr.
    def mark(h,sg):return ('r',sg,h*units,1-2*h)
    V=[]
    for kind,lo,hi in [('r',0,1),('c',0,2),('s',-1,2)]:
        for p,sg,side in product(range(lo,hi),[1] if kind=='c' else [1,-1],[1,-1]):
            for t in range(int(dr<0),m+int(dr<0)):
                V.append((kind,sg,(p+(side<0))*units+side*t,side))
    def idx(a):
        k,s,x,c=a
        if c<0:x=(2 if k=='c' else 1)*units-x
        p,t=divmod(x,units)
        return (k if k=='r' else k+str(p)),t

    @lru_cache(None)
    def kernel(a,b,i,j):
        # When i==j and this is an endpoint CS pair, approach from a legal row.
        tag='J' if a[0]==b[0]=='s' else 'U' if 's' in (a[0],b[0]) else 'A'
        sig=1 if 'c' in (a[0],b[0]) else a[1]*b[1]
        side=a[3]*b[3]
        x,t=idx(a);y,q=idx(b)
        if i==j and a[0]=='c' and b[0]=='s':
            # Move the reconstructed coordinate strictly inside.
            dx=1 if a[2]==b[2] else -1
            pre=dx*a[3]<0
        elif i==j==0:
            pre=True
        else:pre=(t,dr*i)<(q,dr*j)
        if not pre:x,t,y,q=y,q,x,t
        return inverse_entry(tag,x,y,side,sig,t,q)
    @lru_cache(None)
    def inverse_entry(tag,x,y,side,sig,t,q):
        trial=polys[tag,x,y,side,sig]
        tv,qv=F(t,m),F(q,m)
        return rnd(sum((F(z,den)*tv**p*qv**b0 for (p,b0),z in trial.items()),F(0)))

    @lru_cache(None)
    def edge(a,b,i,j):
        if a[0]==b[0]:return 0,0,0,0
        Z={a[0]:(a[2],a[3]*dr*i),b[0]:(b[2],b[3]*dr*j)}
        if 'c' not in Z:
            if a[1]!=b[1]:return 0,0,0,0
            Z['c']=tuple(v+t for v,t in zip(Z['r'],Z['s']))
        if 'r' not in Z:Z['r']=tuple(v-t for v,t in zip(Z['c'],Z['s']))
        x,dx=Z['r'];z,dz=Z['c']
        sg=a[1] if a[0]!='c' else b[1]
        g,e,f,h=cell(x,z,dx,dz)
        return g,sg*e,sg*f,h

    def boundary(h):
        for c in V:
            if c[0]=='c':
                for sg in (1,-1):
                    s='s',sg,c[2]-h*units,c[3]
                    g,e,f,b=cell(h*units,c[2],0,dr*c[3])
                    yield c,s,sg*g,sg*(f if h==0 else e)
    shifts={(h,v):[] for h in range(2) for v in V}
    for h in (0,1):
        for c,s,x,y in boundary(h):
            shifts[h,c].append((s,x))
            shifts[h,s].append((c,x))
    @lru_cache(None)
    def D(h,v,z,i,j):
        return (sum(kernel(v,t,i,3+h)*edge(t,z,3+h,j)[1+h] for t in V)
                +w*sum(kernel(v,t,i,j)*val for t,val in shifts[h,z]))
    W=J=base=mid=pair=0
    for v,z in product(V,repeat=2):
        g,e,f,b=edge(v,z,1,2)
        if v[0]=='r' and z[0]=='c':W-=g*b+e*f
        J+=kernel(v,z,1,2)*b
        base+=e*f
        mid+=D(0,v,z,1,2)*f
        pair+=D(0,v,z,1,2)*D(1,z,v,2,1)
    for h in (0,1):
        for c,s,x,y in boundary(h):
            W-=2*w*x*y
            base+=2*w*x*edge(c,s,1,1)[2-h]
            J+=2*w*y*s[1]*kernel(c,s,1,1)
            if h==1:mid+=w*x*(D(0,c,s,1,2)+D(0,s,c,1,2))
    H0=scale*w
    def row(h):
        out=0
        for sign in (1,-1):
            k=mark(1-h,sign)
            for v in V:
                lv=kernel(k,v,0,1)
                inside=2*H0*edge(k,v,0,1)[1+h]
                inside+=sum(kernel(k,z,0,2)*edge(v,z,1,2)[1+h] for z in V)
                inside+=w*sum(kernel(k,z,0,1)*value for z,value in shifts[h,v])
                out+=sign*lv*inside
        return F(out,w*w*scale**3)
    dd=-sum(a*b*kernel(mark(0,a),mark(1,b),0,0)**2 for a,b in product([1,-1],repeat=2))
    return [F(W,H0**2),F(J,H0**2),row(0),row(1),
            -F(base,H0**2)-F(2*mid,H0**3)-F(pair,H0**4),F(dd,scale**2)]

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--sizes',nargs='+',type=int,default=[1,2,3])
    args=ap.parse_args()
    G=raw('green.json')
    P=physical(G)
    for m in args.sizes:
        M=fast.Inputs(m,G,P)
        for dr in (1,-1):
            a=direct(m,dr,P,G['scale'])
            b=fast.contract(M,dr)
            print(m,'orientation',dr,'equal',sum(p==q for p,q in zip(a,b)),'of 6',
                  'scaled value',decimal(fast.total(a),18),flush=True)
            require(a==b,'discrepancy '+str([p-q for p,q in zip(a,b)]))
if __name__=='__main__':main()
