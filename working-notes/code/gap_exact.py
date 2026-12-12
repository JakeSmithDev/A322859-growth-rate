"""Rational enclosure of the finite log determinants used in the parity test.
Requires python-flint (integer matrices). The extrapolation is heuristic.
"""
from fractions import Fraction as Q
from flint import fmpz_mat
from edge import log_near_one
from certify import show,decimal,require
from time import perf_counter
import argparse

c_lo=Q('1.582273095318854536089736')
c_hi=Q('1.582273095318854537039101')
def log_bound(w,acc=46):
    # Evaluate log(w) with a leading rounded rational bracketing w
    # if it is the ratio of two very large determinant integers.
    require(w>0,'log')
    z=Q(1)
    while w< Q(4,5):
        w*=2
        z/=2
    while w>Q(8,5):
        w/=2
        z*=2
    l=w*10**acc
    a=l.numerator//l.denominator
    v=log_near_one(Q(a,10**acc),acc)[0]
    u=log_near_one(Q(a+1,10**acc),acc)[1]
    b=z.numerator.bit_length()-z.denominator.bit_length()
    # log 2 = log(4/3) + log(3/2) to keep both arguments close to 1.
    adds=[log_near_one(t,acc) for t in (Q(4,3),Q(3,2))]
    rb=[b*sum(p[i] for p in adds) for i in (0,1)]
    return v+min(rb),u+max(rb)

def stationary(n,S,preview=False):
    def rr(a,b):return (a+b//2)//b
    denom=n*S**3
    a=[S]*n
    b=[S]*n
    h=[S]*(3*n)
    ids=[range(n-i,3*n-i,2) for i in range(n)]
    for count in range(1,351):
        ap=[rr(denom,sum(b[j]*h[k] for j,k in enumerate(r))) for r in ids]
        bp=[rr(denom,sum(ap[i]*h[2*j+n-i] for i in range(n))) for j in range(n)]
        fix=ap[0]
        a=[rr(z*S,fix) for z in ap]
        b=[rr(z*fix,S) for z in bp]
        scores=[n*S*S]*(3*n)
        for i,r in enumerate(ids):
            p=a[i]
            for j,k in enumerate(r):scores[k]+=p*b[j]
        hp=[rr(denom,t) for t in scores]
        if max(abs(x-y) for x,y in zip(h,hp))<=S//10**46:break
        h=hp
    else:raise ArithmeticError('factor iterations')
    h=hp
    require(min(h)*20>=9*S,'vacancy lower bound')
    require(a==a[::-1] and b==b[::-1] and h==h[::-1],'reflection')
    g=[[a[i]*b[j]*h[k] for j,k in enumerate(r)] for i,r in enumerate(ids)]
    require(min(map(min,g))*2>=S**3 and max(map(max,g))<=2*S**3,'board range')
    residual=max(max(abs(sum(p)-denom) for p in g),
                 max(abs(sum(p)-denom) for p in zip(*g)),
                 max(abs(x*y-denom) for x,y in zip(h,scores)))
    require(residual*10**43<=denom,'residual')
    if preview:
        print(n,'minimum H',min(h)/S)
        print('g range',min(map(min,g))/S**3,max(map(max,g))/S**3,'eps',float(Q(residual,denom)))
    return g,ids,count,Q(residual,denom)

def finite(n):
    require(2<=n<=512,'input size')
    t0=perf_counter()
    Q0=10**50
    g,ranges,count,eps=stationary(n,Q0)
    S=10**38
    drop=Q0**3//S
    w=n*S
    den=2*w*w
    E=fmpz_mat(2*n,3*n)
    correction=fmpz_mat(2*n,2*n)
    norm=0
    for i,r in enumerate(ranges):
        for j,k in enumerate(r):
            z=(g[i][j]+drop//2)//drop
            E[i,k]=E[n+j,k]=z
            correction[i,n+j]=correction[n+j,i]=2*w*z
            norm+=z*z
    M=correction-2*(E*E.transpose())
    z0=n*S*S
    for i in range(2*n):
        M[i,i]+=den
        for j in range(2*n):
            M[i,j]+=z0 if i//n==j//n else -z0
    opp=[i//n*n+(n-1-i%n) for i in range(2*n)]
    rep=[i for i in range(2*n) if i<opp[i]]
    pos=rep+[i for i in range(2*n) if i==opp[i]]
    # Commutation verified on every entry before using invariant subspaces.
    require(all(M[i,j]==M[opp[i],opp[j]] for i in range(2*n) for j in range(2*n)),'matrix symmetry')
    plus=fmpz_mat([[M[i,j]+(M[i,opp[j]] if j!=opp[j] else 0) for j in pos] for i in pos])
    minus=fmpz_mat([[M[i,j]-M[i,opp[j]] for j in rep] for i in rep])
    det=int(plus.det())*int(minus.det())
    if n<=20:require(int(M.det())==det,'factorization')
    lower,upper=log_bound(Q(2*den**(2*n),det))
    p=Q(norm,w*w)
    err=(234*n+3)*Q(1,10**36)
    l,h=(lower-p)/2-err,(upper-p)/2+err
    print(n,'steps',count,'eps <=',decimal(eps,50,True),'s',round(perf_counter()-t0,2),flush=True)
    show('log Cn',(l,h),32)
    return l,h

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--centers',nargs='+',type=int,default=[8,16,32,64,128])
    ap.add_argument('--pilot',action='store_true')
    o=ap.parse_args()
    if o.pilot:
        for n in (7,8,9,15,16,17,31,32,33):stationary(n,10**50,True)
        return
    cl,ch=log_bound(c_lo)[0],log_bound(c_hi)[1]
    print('finite log-determinant test. Only integer matrix arithmetic.')
    gap={}
    known={}
    for n in o.centers:
        require(n%4==0,'use multiples of four')
        L,R=cl,ch
        for m,h in [(n-1,-1),(n,2),(n+1,-1)]:
            if m not in known:known[m]=finite(m)
            a,b=known[m]
            x,y=Q(m*m*h,2)*a,Q(m*m*h,2)*b
            L+=min(x,y)
            R+=max(x,y)
        show('gap '+str(n),(L,R),21)
        if n//2 in gap:
            l,r=gap[n//2]
            show('Richardson '+str(n),((4*L-r)/3,(4*R-l)/3),21)
        gap[n]=(L,R)
if __name__=='__main__':main()
