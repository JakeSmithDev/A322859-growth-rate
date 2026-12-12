"""Certified coefficients of V(w) and log C(w) for a single equal-score pair.
Rational arithmetic with python-flint. Uses the optimizer and integral
inverse certificates, and no permutation counts. See Section 39.
"""
from math import factorial,lcm,comb
from functools import lru_cache
from fractions import Fraction as F
from flint import fmpq as Q, fmpq_poly as P, fmpz_mpoly_ctx
from mixed_response import raw,decode,proj,integral,rev,frac
from degree_bound import physical
from certify import decimal,require

types=['r','c0','c1','s-1','s0','s1']
one=P([1])
half=P([0,Q(1,2)])
def dot(v,w):return sum(integral(p*q) for p,q in zip(v,w))
def average(v):return sum(map(integral,v))

def solution():
    d=raw('refined.json')
    A,B,L,M=[decode(d[k],d['den']) for k in 'ABLM']
    c=proj(A,[B,rev(B)],[one]*3)[3:]
    H=[L,M,rev(L)]
    require(c[0]==rev(c[2]) and c[1]==rev(c[1]),'section symmetry')
    require(average(c)==integral(A)*integral(B),'section normalization')
    return A,B,H,c

def interval(tag,x,err=F(0),places=19):
    y=frac(x)
    print(tag,'[',decimal(y-err,places),',',decimal(y+err,places,True),']',flush=True)
    return y

def kappas(c):
    # Exact recurrence from c/(1+c) integrating to 1.
    t=Q(1); u=[one]*3
    out=[]
    for j in range(2,25):
        u=[a*b for a,b in zip(u,c)]
        t=average(u)-t
        out.append(t/factorial(j))
        if j<=10:interval('kappa_'+str(j),out[-1],F(2,10**20))
    interval('all repeated labels',sum(out),F(5,10**20))
    return out

def derivative(green,q):
    # In the folded full system, positive reflection, apply I+R to
    # (0,0,0,q). R on t>w is the weighted transpose. Return the six
    # half-panel polynomials and check the scalar contraction.
    d=green['degree']
    pairs=[(i,k-i) for k in range(d+1) for i in range(k+1)]
    block=green['full1']
    S=green['scale']
    a=[2,1,1,2,2,2]
    rhs=[P([])]*3+[p(half) for p in q]
    out=rhs.copy()
    for j in range(3,6):
        x=rhs[j]
        ant=[x.left_shift(k).integral() for k in range(d+1)]
        for i in range(6):
            for (k,l),row in zip(pairs,block):
                u=row[6*i+j]
                v=row[6*j+i]
                if u:
                    out[i]+=(P([ant[l](1)])-ant[l]).left_shift(k)*Q(u,S)
                if v:
                    out[i]+=ant[k].left_shift(l)*Q(v*a[j],S*a[i])
    require(dot(rhs,out)>dot(rhs,rhs),'positive reaction')
    return out,dot(rhs,[v-b for v,b in zip(out,rhs)])

# Integrate on the four triangles cut by the two diagonals of the
# square in the folded half-panel coordinates t,w. Use twice those
# coordinates as integer affine forms on 0<X<Y<1.
ctx=fmpz_mpoly_ctx.get(('X','Y'))
X,Y=ctx.gens()
def form(h):
    return h[0]+h[1]*X+h[2]*Y

def multiply(h,m):return tuple(m*x for x in h)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def incr(a,k):return (a[0]+k,a[1],a[2])
def reflected(a,k):return (k-a[0],-a[1],-a[2])
def sample(a):return 3*a[0]+a[1]+2*a[2]

def triangles():
    # The center maps from (0,0), and adjacent corners from (0,1),(1,1).
    corners=[(0,0),(2,0),(2,2),(0,2),(0,0)]
    for a,b in zip(corners,corners[1:]):
        t,w=[(1,v-u,u-1) for u,v in zip(a,b)]
        require(abs(t[1]*w[2]-t[2]*w[1])==2,'triangle jacobian')
        yield t,w

def at(poly,v,d):
    # Rational polynomial at the integer affine form v divided by d.
    n=max(0,poly.degree())
    num=ctx.constant(0)
    arg=form(v)
    for i,a in reversed(list(enumerate(poly.numer().coeffs()))):
        num=num*arg+int(a)*d**(n-i)
    return num,int(poly.denom())*d**n

def product(*values):
    p,q=values[0]
    for m,n in values[1:]:
        p*=m
        q*=n
    return p,q
def total(*values):
    d=lcm(*(scale for p,scale in values))
    m=sum((p*(d//scale) for p,scale in values),ctx.constant(0))
    return m,d

@lru_cache(None)
def multiple(n):return lcm(*range(1,n+3))
def integrate(term):
    p,d=term
    if not p:return Q(0)
    h=multiple(int(p.total_degree()))
    return Q(sum(int(v)*(h//(int(a)+1))*(h//(int(a+b)+2)) for (a,b),v in p.to_dict().items()),h*h*d)

def contraction(base,G,ans):
    A,B,H,c=base
    R=physical(G)
    degree=G['degree']
    @lru_cache(None)
    def trial(tag,i,j,orientation,t,w):
        if sample(t)>sample(w):return trial(tag,j,i,orientation,w,t)
        require(sample(t)<sample(w),'inverse piece')
        t0,w0=form(t),form(w)
        arr=R[tag,i,j,orientation,1]
        p=ctx.from_dict({pair:z*2**(degree-sum(pair)) for pair,z in arr.items()})
        return p.compose(t0,w0),G['scale']*2**degree

    @lru_cache(None)
    def response(kind,s):
        # Here s equals FOUR times the physical coordinate.
        require(sample(s)%6!=0,'unresolved half panel')
        if sample(s)//6%2:
            s=reflected(s,8 if kind=='c' else 4)
        j=sample(s)//12
        key='r' if kind=='r' else kind+str(j)
        return at(ans[types.index(key)],incr(s,-4*j),2)

    @lru_cache(None)
    def cell(x,z,s):
        require(add(x,s)==z,'coordinate relation')
        if not (0<sample(x)<12 and 0<sample(z)<24):return None
        k=sample(s)//12
        require(-1<=k<=1,'score panel')
        b=z if sample(z)<12 else reflected(z,8)
        t=incr(s,-4*k)
        density=product(at(A,x,4),at(B,b,4),at(H[k+1],t,4))
        slope=total(*(response(k,v) for k,v in zip('rcs',(x,z,s))))
        return density,product(density,slope),at(one+c[k+1],t,4)

    def position(i,t,mirror):
        s=incr(t,4*(0 if i=='r' else int(i[1:])))
        if mirror==-1:s=reflected(s,8 if i[0]=='c' else 4)
        return s

    terms=[Q(0)]*6
    measure=[Q(0)]*3
    for a,(l,k) in enumerate(['rc','rs','cs']):
        for i in [i for i in types if i[0]==l]:
            for j in [j for j in types if j[0]==k]:
                for mirror in (1,-1):
                    for t,w in triangles():
                        u=position(i,t,1)
                        v=position(j,w,mirror)
                        x,z,s=[(u,v,sub(v,u)),(u,add(u,v),v),(sub(u,v),u,v)][a]
                        args=cell(x,z,s)
                        if args is None:continue
                        g,d,b=args
                        measure[a]+=integrate(g)/8
                        r=trial('U' if k=='s' else 'A',i,j,mirror,t,w)
                        terms[a+2]-=integrate(product(d,r))/8
                        if a==0:
                            terms[0]+=integrate(product(g,g,b))/16
                            terms[1]-=integrate(product(g,d))/8
    require(measure[0]==measure[1]==measure[2] and abs(measure[0]-1)<Q(1,10**20),'board measures')
    for i,f in zip(types[3:],c):
        row=R['J',i,i,1,1]
        diag=[0]*(degree+1)
        for (a,b),z in row.items():diag[a+b]+=z
        terms[5]-=integral(P(diag,G['scale'])*(1+f(half)))/2
    return terms

def main():
    base=solution()
    A,B,H,c=base
    k=kappas(c)
    G=raw('green.json')
    f=[one-h for h in H]
    q=[(p+r)/2 for p,r in zip(c,f)]
    d=[(p-r)/2 for p,r in zip(c,f)]
    require(abs(average(d)-k[0])<Q(1,10**20),'lambda')
    ans,reaction=derivative(G,q)
    x=-dot(d,d)-reaction
    y=x+2*k[1]
    for tag,val in [('V_X_second',x),('V_Y_second',y)]:
        interval(tag,val,F(9,10**17),18)
        interval(tag+' / (2 lambda^2)',val/(2*k[0]**2),F(5,10**16),17)
    interval('reaction trial',reaction)
    terms=contraction(base,G,ans)
    for key,v in zip(['density2','density change','row-column','row-score','column-score','score diagonal'],terms):
        interval(key+' trial',v)
    interval('log C_X derivative',sum(terms),F(2,10**15),17)

if __name__=='__main__':main()
