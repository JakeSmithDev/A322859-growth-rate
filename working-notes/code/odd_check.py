"""Interval check for the quadratic inequality used on odd-sized boards.

Uses integer arithmetic only. Missing K*K is nonnegative. Pair each
point with its shift by 1/2, invert the pointwise two by two matrices,
then integrate the squared norm of the conjugated cross kernel.
"""
from fractions import Fraction as F
from pathlib import Path
import json
from edge import powers
from certify import decimal
from outer_check import pieces,deriv,plus,times,union,bound,S

ZERO=(0,0)
ONE=(S,S)
def scale(i,x):
    a,b=x
    if i<0:return b*i,a*i
    return a*i,b*i
def minus(x,y):
    return x[0]-y[1],x[1]-y[0]
def divide(x,y):
    a,b=x;c,d=y
    assert c>0
    return a*S//(c if a<0 else d),-(-b*S//(c if b>0 else d))
def absolute(x):
    return max(x[0],-x[1],0),bound(x)

def factors(N):
    raw=json.loads(Path('data/refined.json').read_text(encoding='ascii'))
    den=raw['den']
    A,B,L,M=[powers(raw[n]) for n in 'ABLM']
    a,da,b,db,l,h=[pieces(v,den,N) for v in (A,deriv(A),B,deriv(B),L,M)]
    ddb=pieces(deriv(deriv(B)),den,N,err=0)
    a0=(A[0]*S//den-1,-(-A[0]*S//den)+1)
    a1=(sum(A)*S//den-1,-(-sum(A)*S//den)+1)
    assert min(u[0] for u in a+b+l+h+[a0,a1])>0
    left=[]
    for i in range(N):
        # x=2t in [i/N,(i+1)/N]. h0=H(2t), h1=H(2t-1).
        x,y,z=b[i],db[i],ddb[i]
        b1=divide(scale(2,y),x)
        b2=plus(scale(4,divide(minus(times(z,x),times(y,y)),times(x,x))),(-10**4,10**4))
        c=((N-i-1)*S//(2*N),-(-(N-i)*S//(2*N)))
        q=minus(b1,times(c,b2))
        g0=times(a0,times(h[i],x));g1=times(a1,times(l[i],x))
        left.append((x,y,q,g0,g1,scale(4,times(g0,h[i])),scale(4,times(g1,l[i]))))
    paired=[]
    for i in range(N):
        x,y,q,g0,g1,h0,h1=left[N-1-i]
        pair=left[i],(x,scale(-1,y),scale(-1,q),g1,g0,h1,h0)
        paired.append(pair)
    boxes=[]
    for d in range(N):
        i,j=max(0,d-1),d
        r,s=N-1-j,N-1-i
        boxes.append(((union(a[i],a[j]),union(da[i],da[j])),
                      (union(a[r],a[s]),union(da[r],da[s]))))
    return paired,boxes

def inverse(pair,half,extra):
    cols=[]
    for x,y,q,g0,g1,_,_ in pair:
        p=scale(2,plus(times(g0,g0),times(g1,g1)))
        cols.append(minus(minus(p,ONE if half else absolute(q)),extra))
    a,d=cols
    b=scale(2,times(pair[0][3],pair[1][4]))
    assert min(a[0],d[0])>0
    det=minus(times(a,d),times(b,b))
    return (divide(d,det),divide(b,det),divide(a,det)),det[0]

def regular(first,second,D,E):
    A,dA=D
    B,dB=E
    y,dy=second[:2]
    x,dx=first[:2]
    L=plus(times(dA,y),times(A,dy))
    R=plus(times(dB,x),times(B,dx))
    return minus(times(first[5],L),times(second[6],R))

def prod(P,R):
    a,b,c=P
    w,x,y,z=R
    return (plus(times(a,w),times(b,y)),plus(times(a,x),times(b,z)),
            plus(times(b,w),times(c,y)),plus(times(b,x),times(c,z)))
def trace(P,Q,R):
    w,x,y,z=R
    a,b,c,d=prod(P,R)
    e,f,g,h=prod(Q,(w,y,x,z))
    return sum(times(p,q)[1] for p,q in ((a,e),(b,g),(c,f),(d,h)))

def check(N,margin=S//20):
    paired,boxes=factors(N)
    extra=(margin,margin)
    inv=[[inverse(t,h,extra) for t in paired] for h in (False,True)]
    total=[0,0]
    for i,(t,u) in enumerate(paired):
        for j in range(i,N):
            y,v=paired[j]
            D,E=boxes[j-i]
            R=(regular(t,y,D,E),ZERO,regular(y,u,E,D),regular(u,v,D,E))
            R1=tuple(minus(r,times(p[2],q[2])) for r,p,q in zip(R,(t,t,u,u),(y,v,y,v)))
            for h,M in enumerate((R,R1)):
                s=trace(inv[h][i][0],inv[h][j][0],M)
                assert s>=0
                total[h]+=(1 if i==j else 2)*s
    for h in (0,1):
        nd=min(u for _,u in inv[h])
        q=F(total[h],S*(2*N)**2)
        print('N',N,'margin',F(margin,S),'half' if h else 'integer',
              'det >=',decimal(F(nd,S),7),'norm_squared <=',decimal(q,9,True))
        if N>=256:assert q<1

if __name__=='__main__':
    for N in (32,64,128,256):check(N)
