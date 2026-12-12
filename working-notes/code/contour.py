"""Exact check of the alternative score variable for (u,v)=(1,1).
No numerical integration or third-party libraries are used.
"""
from fractions import Fraction as F
from math import factorial,comb as C
from certify import add,scale,product,interval,decimal,require

A=[0,2000,-913,578,-418,319,-252,202,-162,130,-102]
base=1000
radius=F(37,50)
K=40

def check():
    q=[[1]]
    for j in range(K):
        q.append(product(q[-1],A))
    L=[0]*(2*K+1)
    for j in range(K+1):
        for k in range(K+1-j):
            # Twice the integral of Q(w)^j * Q(1/w)^k under 1+cos(theta).
            g,h=q[j],q[k]
            m=2*sum(x*y for x,y in zip(g,h))
            m+=sum(x*y for x,y in zip(g,h[1:]))
            m+=sum(x*y for x,y in zip(g[1:],h))
            # (w-1)^j (w^-1-1)^k = (-1)^k (w-1)^(j+k) w^-k
            a=F(m,2*factorial(j)*factorial(k))*(radius/(2*base))**(j+k)
            for h in range(j+k+1):
                L[K-k+h]+=(-1)**abs(j-h)*C(j+k,h)*a
    require(L==L[::-1],'expected real even coefficients')
    p=[L[K]-1]
    x=[2,-4]  # 2 cos(t) where argument is sin(t/2)^2
    a,b=[2],x
    for j in range(1,K+1):
        p=add(p,scale(b,L[K+j]))
        a,b=b,add(product(x,b),scale(a,-1))
    require(p[0]==0,'constant term')
    power_bound=sum(abs(x) for x in A)/F(base)
    t=2*radius*power_bound
    err=t**(K+1)/(factorial(K+1)*(1-t/(K+2)))
    require(t<K+2,'tail ratio')
    print("radius",radius,"degree",K,"absolute bound on eta",power_bound)
    print("tail divided by sin^2(theta/2) <=",decimal(err,14,True))
    for d in (K-1,64,128,256):
        lo,hi=interval(p[1:],d)
        print("degree",d,"Bernstein min >=",decimal(lo,12),"max <=",decimal(hi,12,True))
        require(hi+err<F(-1,100),'mgf bound')
    var=F(sum(x*x for x in A)+sum(x*y for x,y in zip(A,A[1:])),2*base**2)
    print("variance Im eta",var,'<=',decimal(var,10,True))
    require(var*radius<1,'local variance')
    print('All contour checks passed.')

if __name__=='__main__':
    check()

