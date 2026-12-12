"""Construct a valid permutation with any specified legal insertion count."""
import argparse
from insert_check import child,valid,formula

def bounds(n):
    m,l=n//2,(n+1)//2
    return l+1-(2*l-1)//3,l+1+m//2-int(m==2)

def make(n,t):
    lo,hi=bounds(n)
    assert n>=1 and lo<=t<=hi
    m,l=n//2,(n+1)//2
    j=t-l-1
    B=[0]*(l+1)
    if j<=0:
        h=-j
        q=h//2
        a=h+1+int((h+1+m)%2==0)
        A=[0]+[m+a-i for i in range(1,m+1)]
        for r in range(1,q+1):B[q+1+r]=2*r
        for r in range(1,h-q+1):B[2*q+1+r]=2*r-1
        if a==h+2:B[q+1]=h+1
    elif 2*j<m:
        a=m-2*j
        A=[0]+[m+a-i for i in range(1,m+1)]
        for z in range(1,a):B[z]=a-z
    else:
        assert m%2==0 and m>=4
        q=m//2
        A=[0]+[m+2-i for i in range(1,m+1)]
        if m==4:
            A=[0,3,5,2,1]
            b=4
        elif q%2:
            A[q],A[q+1]=q+1,1
            b=q+2
        else:
            A[q-1],A[q+1],A[m]=2,m+6,q+1
            B[1]=1
            b=q+3
        B[b-(1+n%2)]=b
    used=set(A+B)
    rem=iter(x for x in range(n,0,-1) if x not in used)
    for z in range(1,l+1):
        if not B[z]:B[z]=next(rem)
    assert next(rem,None) is None
    p=[n-(B[(n-i+1)//2] if (n-i)%2 else A[(n-i)//2]) for i in range(n)]
    assert valid(p) and formula(p)==t,(n,t,A,B,p)
    return p

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--last',type=int,default=256)
    p.add_argument('--direct',type=int,default=40)
    o=p.parse_args()
    made=tests=0
    for n in range(1,o.last+1):
        lo,hi=bounds(n)
        for t in range(lo,hi+1):
            a=make(n,t)
            made+=1
            if n<=o.direct:
                assert sum(valid(child(a,i)) for i in range(n+1))==t
                tests+=n+1
            if n in (4,8,10,12,15,20,23,24,25) and t in (lo,hi):
                print('n',n,'t',t,'p',*a)
    print('Verified',made,'constructed cases through',o.last,'with',tests,'direct moves through',o.direct)

if __name__=='__main__':main()
