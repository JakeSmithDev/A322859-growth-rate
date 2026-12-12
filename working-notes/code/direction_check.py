"""Check directional counts and the polynomial tests with the standard library."""
from pathlib import Path
from math import comb,gcd,factorial
from itertools import accumulate
import argparse
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data'

def lines(p):
    return [line.split() for line in p.read_text(encoding='ascii').splitlines() if line.strip()]

def test_distributions(table):
    dist={}
    for row in lines(DATA/'direction-penalties.txt')[1:]:
        n,u,v,*d=map(int,row)
        assert 1<=v<=u<n and all(q>=0 for q in d) and d[-1]>0
        assert sum(d)==factorial(n) and d[0]==table[n,u,v]
        total=sum((n-j*u)*(n-j*v) for j in range(1,(n-1)//u+1))
        assert sum(j*x for j,x in enumerate(d))==total*factorial(n-2)
        dist[n,u,v]=d
    assert len(dist)==sum(comb(n,2) for n in range(2,11))
    failed=[]
    checked=0
    for (n,u,v),a in dist.items():
        for r,s,move in [(u+1,v,'u'),(u,v+1,'v'),(u+1,v-1,'transfer')]:
            if not 1<=s<=r<n:continue
            b=dist[n,r,s]
            d=max(len(a),len(b))-1
            co=list(accumulate((b[i] if i<len(b) else 0)-(a[i] if i<len(a) else 0)
                               for i in range(d+1)))
            assert co.pop()==0
            # These are the ordinary powers after division by 1-q.
            for j in range(d):
                bern=sum(F(c*comb(j,i),comb(d-1,i)) for i,c in enumerate(co[:j+1]))
                if bern<0 or bern==0 and not (n==4 and u==v==2 and move=='transfer' and j==0):
                    raise ArithmeticError(('penalty',n,u,v,r,s,j,bern))
            if min(co)<0:
                failed.append((n,u,v,r,s,co.index(min(co)),min(co)))
            checked+=1
    print('Checked distributions',len(dist),'Bernstein comparisons',checked)
    print('Negative cumulative comparisons',len(failed))
    p=[a for a in failed if gcd(*a[1:3])==gcd(*a[3:5])==1]
    print('Among primitive endpoints',p)
    assert p==[(9,5,3,5,4,3,-48)]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--diag',type=Path,default=DATA/'diagonal-read24.txt')
    p.add_argument('--through',type=int,default=24,choices=[18,24,25,26,27])
    p.add_argument('--save',type=Path)
    o=p.parse_args()
    T={}
    def add(n,u,v,val):
        assert 1<=v<=u and 0<val<=factorial(n)
        if (n,u,v) in T:assert T[n,u,v]==val
        T[n,u,v]=val
    paths=[DATA/'direction-counts.txt',DATA/'twostep.txt']
    if o.through>24:paths.extend([DATA/'direction-counts27.txt',DATA/'twostep27.txt'])
    for path in paths:
        for row in lines(path)[1:]:
            add(*map(int,row))
    for n,a in lines(DATA/'counts.txt'):
        add(int(n),2,1,int(a))
    for u,v,n,a in lines(DATA/'slope-counts.txt'):
        add(int(n),int(u),int(v),int(a))
    for path in [DATA/'diagonal-read18.txt',o.diag]:
        for row in lines(path)[2:-1]:
            n,_,_,a=map(int,row)
            add(n,1,1,a)
    diagonal=max(n for n,u,v in T if u==1 and v==1)
    assert diagonal>=min(o.through,25)
    increments=transfers=primitive=trans_prim=0
    nonstrict=[]
    output=[]
    for n in range(2,o.through+1):
        for u in range(1+(n>diagonal),n):
            for v in range(1,u+1):
                a=T[n,u,v]
                assert 0<a<factorial(n)
                for r,s in ((u+1,v),(u,v+1)):
                    if r<n and s<=r:
                        assert T[n,r,s]>a
                        increments+=1
                if v>=2 and u+1<n:
                    b=T[n,u+1,v-1]
                    transfers+=1
                    if b<=a:nonstrict.append((n,u,v,a,b))
                    if gcd(u,v)==gcd(u+1,v-1)==1:trans_prim+=1
                if gcd(u,v)==1:
                    if u>=3:assert a>T[n,2,1]
                    if u==2 and n<=diagonal:assert a>T[n,1,1]
                    primitive+=1
                output.append(f'{n} {u} {v} {a}')
    print('Through n',o.through,'active ordered pairs with u>=v',len(output),'primitive',primitive)
    if o.through>diagonal:print('The (1,1) column ends at n',diagonal)
    print('Strict coordinate increments',increments)
    print('Fixed-sum unit transfers',transfers,'primitive at both ends',trans_prim)
    print('Nonstrict transfers (n,u,v,start,end)',nonstrict)
    assert nonstrict==[(4,2,2,18,18)]
    test_distributions(T)
    if o.save:o.save.write_text('n u v count\n'+'\n'.join(output)+'\n',encoding='ascii',newline='\n')
    print('All directional checks passed.')
if __name__=='__main__':main()
