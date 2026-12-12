"""Uniform-weight integer checks for the sixth-order term. Standard library.

Compute the four types of lattice sums, retaining all coincident numerical
labels. Also compare the faster span formulas with literal endpoint and
free-coordinate loops. Polynomial interpolation here is a finite check.
"""
from fractions import Fraction as F
from itertools import product
from eighth import evaluate,factors,combine,DATA
import json

names=('B','C','C1','C2','G','Gid','D1','D2')
def length(n,*z):return max(0,n-max(z)+min(z))

def direct(n):
    B=C=C1=C2=G=Gid=D1=D2=0
    for h,j in product(range(n),repeat=2):
        if (j-h)%8:continue
        a=(h+j)//2
        b=(3*h+j)//4
        w=(j-h)//4
        for t in range(n):
            g=2*t-h
            if 0<=a+g<2*n and 0<=b+g<2*n:B+=1
            for l in range(n):
                x=2*l-2*t+a
                if (0<=2*t+j-a<2*n and 0<=2*l+w<2*n
                    and 0<=x<n and 0<=x-w<n):D1+=1
                if (0<=2*t-w<2*n and 0<=2*t-2*w<2*n and 0<=l-w<n):D2+=1
    for h,i,j in product(range(n),repeat=3):
        if (i+j)%2:continue
        a=(i+j)//2
        if (a+h)%2:continue
        b=(a+h)//2
        for t in range(n):
            g=2*t-a
            if 0<=b+g<2*n and 0<=j+g<2*n and not ((b+g)%2 or (j+g)%2):
                C+=1
                if h==j:C1+=1
                if h==i:C2+=1
            d=2*t-h
            if (b+d)%2 or not 0<=b+d<2*n:continue
            for l in range(n):
                g=2*l-a
                if not (j+g)%2 and 0<=j+g<2*n:
                    G+=1
                    if h==i:Gid+=1
    return B,C,C1,C2,G,Gid,D1,D2

def rapid(n):
    B=C=C1=C2=G=Gid=D1=D2=0
    w=(n-1)//8
    for s in range(-w,w+1):
        N=n-8*abs(s)
        M=n-2*abs(s)
        B+=N*M
        D2+=N*M*M
        for d in range(1-n,n):
            D1+=length(n,0,8*s,4*s+2*d,2*s+2*d)*length(n,0,2*s,d,d+s)
    w=(n-1)//4
    for u in range(-w,w+1):
        for v in range(-w,w+1):
            m=length(n,0,4*u-2*v,4*u+2*v)
            if m:
                c=m*length(n,0,-u,v)
                g=m*(n-abs(u))*(n-abs(v))
                C+=c
                G+=g
                if v==-2*u:C1+=c
                if v==2*u:C2+=c;Gid+=g
    return B,C,C1,C2,G,Gid,D1,D2

def coefficient(data,power):
    total=F(0)
    for a,y in data.items():
        p=[1]
        den=1
        for b in data:
            if b==a:continue
            den*=a-b
            p=[u-b*v for u,v in zip([0]+p,p+[0])]
        total+=F(y*p[power],den)
    return total

def main():
    trial=json.loads((DATA/'refined.json').read_text(encoding='ascii'))
    areas=evaluate(factors(trial,True))
    U,V=combine(areas)
    period=24
    raw={}
    print('n',*names)
    for n in range(1,period*8+1):
        a=rapid(n)
        if n<=18 and direct(n)!=a:raise ArithmeticError((n,a,direct(n)))
        raw[n]=a
        print(n,*a)
    answer={}
    print('n mod 24, coefficients at orders one and two in raw counts, combination')
    for j in range(1,period+1):
        vals=[]
        for i in range(8):
            data={j+period*k:raw[j+period*k][i] for k in range(6)}
            curve=[coefficient(data,l) for l in range(6)]
            for k in (6,7):
                n=j+period*k
                if sum(x*n**t for t,x in enumerate(curve))!=raw[n][i]:
                    raise ArithmeticError(('holdout',names[i],n))
            vals.append(curve[1 if i<4 else 2])
        B,C,C1,C2,G,Gid,D1,D2=vals
        s=-8*B+4*C-4*(C1+C2)-G+2*Gid+2*(D1+D2)
        answer[j%period]=s
        print(j%period,*vals,s)
    print('n mod 24, projected part, prediction')
    for j in range(period):
        z=(answer[j]-answer[(j+12)%period])/2
        v=sum((U,V,-U,-V)[len(range(r,j,2))%4] for r in (0,1))
        print(j,z,v)
        if z!=v:raise ArithmeticError((j,z,v))
    print('Direct counts through 18 and all 384 held-out interpolations agree.')
    print('Uniform cosine and sine',U,V)

if __name__=='__main__':main()
