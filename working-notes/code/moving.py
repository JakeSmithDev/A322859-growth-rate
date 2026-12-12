"""Exact collision distributions for large slopes, standard library only.
The generating variable below is t=z-1. Its coefficients count marked pairs.
"""
from pathlib import Path
from math import comb,factorial,exp,gcd
from itertools import permutations
from collections import Counter
import argparse

def path_matchings(n,v,cut):
    p=[1]
    for r in range(min(v,n)):
        size=1+(n-1-r)//v
        q=[comb(size-j,j) for j in range(min(cut,size//2)+1)]
        w=[0]*min(len(p)+len(q)-1,cut+1)
        for i,a in enumerate(p):
            for j,b in enumerate(q[:len(w)-i]):w[i+j]+=a*b
        p=w
    return p+[0]*(cut+1-len(p))

def chain_coeff(A,B):
    # Coefficients of (1+x)^A (1+2x)^B.
    # Compute by differentiating, multiplying by (1+x)(1+2x),
    # and comparing consecutive powers.
    p=[1]
    for j in range(A+B):
        z=(A+2*B-3*j)*p[j]+(2*(A+B)-2*(j-1))*(p[j-1] if j else 0)
        if z%(j+1):raise ArithmeticError('coefficient division')
        p.append(z//(j+1))
    return p

def shape(n,u):
    # Counts of paths of length two and three in vertices.
    B=max(0,n-2*u)
    A=max(0,n-u)-2*B
    if A<0 or 3*u<n:raise ValueError('chains longer than three')
    return A,B

def distribution(n,u,v):
    if not (n>=2 and u>=v>0 and gcd(u,v)==1):
        raise ValueError('require a primitive pair u>=v>0')
    fact=[factorial(i) for i in range(n+1)]
    marked=[0]*(n+1)
    if 2*u>=n:
        m=max(0,n-u)
        C=path_matchings(n,v,m)
        for i in range(m+1):
            marked[i]=comb(m,i)*fact[i]*C[i]*fact[n-2*i]
    elif 3*v>=n:
        A,B=shape(n,u)
        a,b=shape(n,v)
        # k=triples, l-k=two-step pairs, i=one-step pairs.
        # Aggregate terms by total component count p and number of triples k.
        weight={}
        for l in range(min(B,b)+1):
            R=chain_coeff(A,B-l)
            C=chain_coeff(a,b-l)
            common=comb(B,l)*comb(b,l)*fact[l]
            for i,(x,y) in enumerate(zip(R,C)):
                q=common*x*y*fact[i]
                p=i+l
                for k in range(l+1):
                    if 2*p+k>n:raise ArithmeticError('too many cells')
                    weight[p,k]=weight.get((p,k),0)+q*comb(l,k)
        for (p,k),w in weight.items():
            # t^(p+k) (3+t)^k
            base=w*fact[n-2*p-k]
            for j in range(k+1):
                marked[p+k+j]+=base*comb(k,j)*3**(k-j)
    else:
        raise ValueError('need 2u>=n or 3v>=n')
    z=[0]*(n+1)
    for i,w in enumerate(marked):
        if not w:continue
        for j in range(i+1):z[j]+=(-1)**(i-j)*comb(i,j)*w
    while z[-1]==0:z.pop()
    count=sum((n-u*d)*(n-v*d) for d in range(1,(n-1)//u+1))
    if min(z)<0 or sum(z)!=fact[n] or sum(i*w for i,w in enumerate(z))!=count*fact[n-2]:
        raise ArithmeticError('distribution or mean')
    return z,count

def brute(n,u,v):
    cnt=Counter()
    for p in permutations(range(n)):
        q=Counter(u*x-v*i for i,x in enumerate(p))
        cnt[sum(t*(t-1)//2 for t in q.values())]+=1
    return [cnt[i] for i in range(max(cnt)+1)]

def cases():
    for m in [4,8,16,32,64,96]:
        n=3*m
        yield n,m+1,m
        yield n,2*m,1
        yield n,n-1,1
        yield n,n,1

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--save',type=Path,required=True)
    a=p.parse_args()
    checks=0
    for n in range(2,9):
        for u in range(1,n+1):
            for v in range(1,u+1):
                if gcd(u,v)!=1 or (2*u<n and 3*v<n):continue
                law,count=distribution(n,u,v)
                if law!=brute(n,u,v):raise ArithmeticError(('brute',n,u,v))
                checks+=1
    print('complete distribution checks vs direct enumeration n=2..8:',checks)
    checks=0
    for row in (Path(__file__).resolve().parents[1]/'data/slope-counts.txt').read_text().splitlines():
        u,v,n,ans=map(int,row.split())
        if n>=2 and (2*u>=n or 3*v>=n):
            if distribution(n,u,v)[0][0]!=ans:raise ArithmeticError('slope count')
            checks+=1
    print('agreement on zero collisions vs subset-zeta counts:',checks)
    print('n u v N mean P0 exp(-mean) P0/exp(-mean)-1 TV_to_Poisson')
    with a.save.open('w',encoding='ascii',newline='\n') as out:
        print('n u v counts_for_0_1_2_..._equal_score_pairs',file=out)
        for n,u,v in cases():
            law,N=distribution(n,u,v)
            print(n,u,v,*law,file=out,flush=True)
            lam=N/(n*(n-1))
            q=exp(-lam)
            prob=law[0]/factorial(n)
            # 1-sum of probability overlaps includes the entire Poisson tail.
            pois=q;common=0.
            for i,z in enumerate(law):
                common+=min(z/factorial(n),pois)
                pois*=lam/(i+1)
            print(n,u,v,N,' '.join('%.12g'%x for x in (lam,prob,q,prob/q-1,max(0.,1-common))),flush=True)
if __name__=='__main__':main()
