"""Uniform four- and six-cell counts for a range of primitive slopes.
Standard library. Archive all raw values, together with the linear terms
and the two checks on each residue. A finite test, no asymptotic fitting.
"""
from math import gcd
from fractions import Fraction as F
from itertools import product
from thirds_test import raw,interpolate

def ramp(n,x,y):
    # Value of sum_m (n-x |m|)_+ (n-y |m|)_+ on all integer m.
    q=(n-1)//max(x,y)
    return (2*q+1)*n*n-n*(x+y)*q*(q+1)+x*y*q*(q+1)*(2*q+1)//3

def direct4(n,a,b):
    result=0
    for x,z in product(range(n),repeat=2):
        h,r=divmod(x+z,2)
        if r or (a*(h-x))%b:continue
        result+=max(0,n-abs(a*(h-x)//b))
    return result

def hexagon(n,a,b):
    # Sort the three displacements about their mean. Up to a sign
    # they are (-l,l-m,m), ceil(m/2)<=l<=m, with largest magnitude m.
    s=n*n
    for m in range(1,min((n-1)//a,2*(n-1)//(3*b))+1):
        lo=(m+1)//2
        hi=min(m,(n-1)//b-m)
        if lo>hi:continue
        w=hi-lo+1
        # Both signs and all permutations, except on two boundaries.
        total=12*w*(n-b*m)-6*b*w*(hi+lo)
        if 2*lo==m:total-=6*(n-b*(m+lo))
        if hi==m:total-=6*(n-2*b*m)
        s+=total*(n-a*m)
    return s

def shapes(n,a,b):
    return (ramp(n,2*b,a),hexagon(n,a,b),
            ramp(n,3*b,2*a),ramp(n,3*b,a),ramp(n,3*b,2*a))

def model(n,a,b):
    i=max(0,1-F(a,2*b))
    u=max(0,1-F(2*a,3*b))
    v=max(0,1-F(a,3*b))
    r2=F(0)
    r3=F(0)
    for r in range(b):
        k=len(range(r,n,b))
        r2+=F(1,8)*i*(-1)**k
        r3+=F(4,9)*((2*u+v)*(2,-1,-1)[k%3]+u*(0,1,-1)[k%3])
    return r2,r3

def project(xs,d):
    return [x-sum(xs[i%d::d],F(0))/(len(xs)//d) for i,x in enumerate(xs)]

def least(xs):
    for d in range(1,len(xs)+1):
        if not len(xs)%d and xs[:-d]==xs[d:]:return d
    raise ArithmeticError('period')

def phases(u,v):
    # Root sets are represented by rational arguments in units of one turn.
    def roots(m):return {F(j,m) for j in range(m)}
    d=u*v
    ans=roots(u)|roots(v)
    for a,b in ((u,v),(v,u)):
        if a<2*b:ans.update(roots(2*b)-roots(d))
        if a<3*b:ans.update(roots(3*b)-roots(2*d))
    return len(ans)

def main():
    cases=[(1,1),(2,1),(3,1),(3,2),(4,3),(5,2),(5,3),(7,3),(9,2),(10,3),(11,4),(13,6)]
    small=held=linear=0
    summaries=[]
    for u,v in cases:
        if gcd(u,v)!=1:raise ArithmeticError('non-primitive')
        d=u*v
        L=6*d
        total=[F(0)]*L
        for a,b in ((v,u),(u,v)):
            print('x step',a,'y step',b,'modulus',L)
            print('n square H3 H2 V W')
            data={}
            for n in range(1,7*L+1):
                row=shapes(n,a,b)
                print(n,*row)
                if n<=min(7*L,27):
                    if row!=(direct4(n,a,b),)+raw(n,a,b):
                        raise ArithmeticError(('enumeration',a,b,n))
                    small+=len(row)
                data[n]=row
            T2=[];T3=[];P2=[];P3=[]
            print('n modulo modulus | linear terms square H3 H2 V W')
            for j in range(1,L+1):
                y=[]
                for pos in range(5):
                    val,coeff=interpolate({n:data[n][pos] for n in range(j,j+5*L,L)})
                    for n in (j+5*L,j+6*L):
                        if val(n)!=data[n][pos]:raise ArithmeticError(('holdout',a,b,n,pos))
                        held+=1
                    y.append(coeff)
                print(j%L,*y)
                T2.append(-y[0]/2)
                T3.append(F(2,3)*y[1]-2*sum(y[2:]))
                x2,x3=model(j,a,b)
                P2.append(x2);P3.append(x3)
                total[j-1]+=x3
            print('n modulo modulus | second-root projection prediction third-root projection prediction')
            for j,(s,x,t,y) in enumerate(zip(project(T2,d),project(P2,d),
                                            project(T3,2*d),project(P3,2*d)),1):
                print(j%L,s,x,t,y)
                if s!=x or t!=y:
                    raise ArithmeticError(('prediction',a,b,j,s,x,t,y))
                linear+=2
        k=least(total)
        m=k*(2*d)//gcd(k,2*d)
        expect=2*d if v%3==0 and u>=3*v else 6*d
        if m!=expect:raise ArithmeticError(('lcm',u,v,m,expect))
        summaries.append((u,v,k,m,phases(u,v)))
    print('u v period_T3 combined_period recurrence_bound')
    for x in summaries:print(*x)
    print('Direct counts',small,'held-out counts',held,'linear comparisons',linear,'all matched.')

if __name__=='__main__':main()
