"""Check the large-size exposure identities by exact finite enumeration.
Use a positive, deliberately asymmetric integer array as v_j in (258).
Each subset is checked by reconstructing all earlier rows, their used
columns and their used scores.
"""
from fractions import Fraction as F
from itertools import permutations,combinations
from math import comb
from certify import require

def binom(n,k):return comb(n,k) if n>=k>=0 else 0

def check(n):
    N=n-1
    v=[[1+(2+13*i+19*j+i*j+7*j*j)%23 for j in range(n)] for i in range(n)]
    cell=[[0]*n for _ in range(n)]
    f=[0]*(3*n)
    c=[0]*(3*n)
    for i in range(n):
        for j in range(n):c[n+2*j-i]+=v[i][j]
    c=[F(x,n) for x in c]
    subsets=[[([l for l in range(N) if l not in current],current)
              for current in combinations(range(N),k)] for k in range(N+1)]
    available_sums=[0]*n
    total=0
    checked=0
    for pi in permutations(range(n)):
        score=[n+2*j-i for i,j in enumerate(pi)]
        own={s:i for i,s in enumerate(score)}
        if len(own)!=n:continue
        total+=1
        for i,j in enumerate(pi):
            f[score[i]]+=1
            cell[i][j]+=1
        for i in range(n):
            rows=[l for l in range(n) if l!=i]
            columns=[pi[l] for l in rows]
            scores=[score[l] for l in rows]
            always=[0]*N
            twice=[0]*N
            value=v[i]
            for l,j in enumerate(columns):
                s=n+2*j-i
                if s not in own:always[l]=(N-2)*value[j]
                else:
                    a=rows.index(own[s])
                    require(a!=l,'coincident owners')
                    twice[l]+=value[j]
                    twice[a]+=value[j]
            for k,choices in enumerate(subsets):
                a=[x+(k-1)*y for x,y in zip(always,twice)]
                ok=[0]*n
                sums=[0]*N
                residual_sum=0
                for earlier,later in choices:
                    used={columns[l] for l in earlier}
                    hits={scores[l] for l in earlier}
                    actual=0
                    for j in range(n):
                        if j not in used and n+2*j-i not in hits:
                            ok[j]+=1
                            actual+=value[j]
                    available_sums[k]+=actual
                    residual=actual*(N-2)-sum(a[l] for l in later)
                    residual_sum+=residual
                    for l in later:sums[l]+=residual
                    checked+=1
                require(all(t*N==residual_sum*k for t in sums),'covariance')
                for j in range(n):
                    needed=0 if j==pi[i] else 1+int(n+2*j-i in own)
                    require(ok[j]==binom(N-needed,k-needed),'owner count')
    # In (247) take nu=v and z=1+u*c. The resulting v_j in (258)
    # then agrees with our integer test independent of k.
    ell=F(n-1,n-2)
    for k,y in enumerate(available_sums):
        u=F(k,N)
        F0=[F(x,total) for x in f]
        base=sum(h*(1-(1-u)*prob) for h,prob in zip(c,F0))/n
        B=sum(cell[i][j]*(v[i][j]*(1+ell*u)+c[n+2*j-i]*(1-2*ell*u))
              for i in range(n) for j in range(n))/(n*total)-sum(c)/n
        rhs=base+(1-u)/(k+1)*B
        require(rhs==F(y,comb(N,k)*total*n*(k+1)),'rank identity')
    print(n,total,checked,n*n*n*total,n*N*n*total,n,flush=True)

if __name__=='__main__':
    print('n permutations subsets availability-tests covariance-tests rank-identities')
    for n in range(4,9):check(n)
    print('All exact subset and rank comparisons agreed.')
