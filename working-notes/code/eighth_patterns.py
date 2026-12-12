"""Potential obstructions to the simultaneous translation at absolute order 6.
Triples of partial partitions on r cells, missing incidences in <=2 families.
"""
from itertools import combinations,permutations
from math import lcm,factorial
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
def blocks(n,r):
    return tuple(i for i in range(r) if n>>i&1)

@lru_cache(None)
def gen(x):
    if not x:return [()]
    root=x&-x
    out=[]
    i=x
    while i:
        if i&root and i!=root:
            out.extend((i,)+t for t in gen(x^i))
        i=(i-1)&x
    return out

def links(P,r):
    return sum(1<<(i*r+j) for x in P for i,j in combinations(blocks(x,r),2))

@lru_cache(None)
def partitions(r,z):
    # z missing positions. Generate each partial partition once.
    groups={}
    for x in range(1<<r):
        if x.bit_count()!=r-z:continue
        for P in gen(x):
            key=tuple(sorted(v.bit_count() for v in P))
            groups.setdefault(key,[]).append((tuple(sorted(P)),links(P,r)))
    return groups

def diagonal(entries,r):
    # integer row/column operations, each invertible over Z
    A=[[x>>v&1 for x in entries] for v in range(r)]
    q=1
    for i in range(r):
        while True:
            pos=next(((a,b) for a in range(i,r) for b in range(i,len(entries)) if A[a][b]),None)
            if not pos:return 0
            a,b=pos
            A[i],A[a]=A[a],A[i]
            for row in A:row[i],row[b]=row[b],row[i]
            p=A[i][i]
            fail=False
            for j in range(i+1,r):
                if A[j][i]:
                    v=A[j][i]//p
                    A[j]=[z-v*w for z,w in zip(A[j],A[i])]
                    if A[j][i]:
                        A[i],A[j]=A[j],A[i]
                        fail=True
                        break
            if fail:continue
            for j in range(i+1,len(entries)):
                if A[i][j]:
                    v=A[i][j]//p
                    for row in A:row[j]-=v*row[i]
                    if A[i][j]:
                        for row in A:row[j],row[i]=row[i],row[j]
                        fail=True
                        break
            if fail:continue
            q=lcm(q,abs(p))
            break
    return q

def pretty(t,r):
    def shape(P):
        pins=blocks(((1<<r)-1)^sum(P),r)
        return '.'.join(''.join(str(i) for i in blocks(x,r)) for x in P)+'-'+''.join(str(i) for i in pins)
    return ' | '.join(map(shape,t))

def orbit(T,r):
    # Track the canonical order used for C. Permute edges and families.
    for perm in permutations([1<<i for i in range(r)]):
        inv={x:sum(perm[i] for i in blocks(x,r)) for P in T for x in P}
        S=tuple(tuple(sorted(inv[x] for x in p)) for p in T)
        for t in permutations(S):yield t

def search(r):
    examples=[]
    tally=Counter()
    seen=set()
    for ma in range(2,r+1):
        for mb in range(ma+1):
            for c,cc in partitions(r,0).items():
                C,z=cc[0]
                for b,bb in partitions(r,mb).items():
                    for a,aa in partitions(r,ma).items():
                        if len(a)+len(b)+len(c)!=2*r-6:continue
                        if mb==ma and a>b or not mb and b>c: continue
                        if (r-2*len(a))+(r-2*len(b))+(r-2*len(c))>r:continue
                        for B,y in bb:
                            if z&y:continue
                            for A,x in aa:
                                if (z|y)&x:continue
                                k=diagonal(A+B+C,r)
                                tally[k]+=1
                                if k and 6%k:
                                    T=A,B,C
                                    if T not in seen:
                                        print(r,'minimal',k,a,b,c,'pins',ma,mb,pretty(T,r),flush=True)
                                        examples.append(T)
                                        seen.update(orbit(T,r))
    print(r,sorted(tally.items()),flush=True)
    return examples



def make(fam,r):
    p=list(fam[0][1])
    P=len(p)
    cols=[(i,X) for i,(groups,pins) in enumerate(fam) for X in groups]
    M=[[F(1 if i!=1 else -1) if q in g else F(0) for i,g in cols]+[F(-int(q==j)) for j in p] for q in range(r)]
    todo=[]
    for j in range(len(cols)):
        i=len(todo)
        a=next((a for a in range(i,r) if M[a][j]),None)
        if a is None:continue
        M[a],M[i]=M[i],M[a]
        v=M[i][j]
        M[i]=[w/v for w in M[i]]
        for k in range(r):
            if k!=i and M[k][j]:
                v=M[k][j]
                M[k]=[x-v*y for x,y in zip(M[k],M[i])]
        todo.append(j)
    assert len(todo)==r
    free=[i for i in range(len(cols)) if i not in todo]
    co=[]
    for i in range(len(cols)):
        if i in todo:
            row=M[todo.index(i)]
            co.append(row[-P:]+[-row[j] for j in free])
        else:co.append([F(0)]*P+[F(int(i==j)) for j in free])
    for j,value in enumerate(p):
        cols.append((0,(value,)))
        co.append([F(int(j==h)) for h in range(P+len(free))])
    return cols,co
def variants(cols,co,p,r):
    # identify some of the originally missing positions.
    for pair in [None]+(list(combinations(range(p),2)) if p==3 else []):
        def key(row):
            x=list(row)
            if pair:
                i,j=pair
                x[i]+=x[j]
                del x[j]
            return tuple(x)
        new={}
        merged=False
        for (i,V),row in zip(cols,co):
            n=(i,key(row))
            if n in new and n[0]==0 and len(new[n])==1 and len(V)==1:new[n].append(V[0])
            elif n in new:merged=True;break
            else:new[n]=list(V)
        if not merged:
            G=tuple(tuple(sorted(sum(1<<h for h in row) for (j,z),row in new.items() if i==j)) for i in range(3))
            print('  valid',pair,'den',lcm(*(x.denominator for (j,z) in new.keys() for x in z)),
                'partitions',pretty(G,r))
            a=0;b=0
            for perm in permutations([1<<h for h in range(r)]):
                t=tuple(tuple(sorted(sum(perm[q] for q in blocks(x,r)) for x in H)) for H in G)
                if t==G:a+=1
                if t==(G[0],G[2],G[1]):b+=1
            wt=F(1,a)
            for H in G:
                for x in H:wt*=(-1)**(x.bit_count()-1)*factorial(x.bit_count()-1)
            print('   Aut,AutBC,wt',a,b,wt)
            yield G,wt

def as_blocks(T,r):
    return [(tuple(blocks(x,r) for x in P),blocks(((1<<r)-1)^sum(P),r)) for P in T]

def signature(T,r):
    # Canonical tuple among all edge permutations, with colors preserved.
    b=None
    for perm in permutations([1<<h for h in range(r)]):
        inv={x:sum(perm[i] for i in blocks(x,r)) for P in T for x in P}
        t=tuple(tuple(sorted(inv[x] for x in p)) for p in T)
        if b is None or t<b:b=t
    return b

def main():
    allowed=set()
    for r in (6,7,8):
        cases=search(r)
        for T in cases:
            print('Case',r,pretty(T,r))
            fam=as_blocks(T,r)
            assert not fam[1][1] and not fam[2][1]
            cols,rows=make(fam,r)
            forced=any(i==j and x==y for ((i,_),x),((j,_),y) in combinations(zip(cols,rows),2))
            if forced:
                print('  forced coincidence')
                continue
            print('  coefficients of the pins followed by free variables')
            for (i,p),row in zip(cols,rows):
                print('  ','ABC'[i],''.join(map(str,p)),*row)
            for G,weight in variants(cols,rows,len(fam[0][1]),r):
                for H in (G,(G[0],G[2],G[1])):
                    allowed.add((r,signature(H,r),weight))
    tally=Counter((r,w) for r,T,w in allowed)
    expect={(7,F(-8)):1,(7,F(4)):1,(7,F(-4)):2,(8,F(-1)):1,(8,F(2)):3}
    for key in sorted(tally):print('edges',key[0],'weight',key[1],'count',tally[key])
    if dict(tally)!=expect:raise ArithmeticError(tally)
    print('All eight colored types and weights match.')

if __name__=='__main__':main()
