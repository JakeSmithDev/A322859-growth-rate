"""Independent enumeration, parity and root checks for the obstruction counts."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from math import factorial
from pathlib import Path
from certify import decimal

DATA=Path('data')
def lines(base):
    return (DATA/(base+'.txt')).read_text(encoding='ascii').splitlines()

def root(a,b,k,scale=10**15):
    # Return floor(scale*(a/b)^(1/k)) for a/b in [0,1].
    assert 0<=a<=b and b>0
    l,h=0,scale+1
    w=a*scale**k
    while h-l>1:
        m=(h+l)//2
        if m**k*b<=w:l=m
        else:h=m
    return F(l,scale)

def direct(k):
    sets=Counter()
    def rec(free,ds,targets):
        if not free:
            sets[targets]+=1
            return
        x=min(free)
        for d in ds:
            if x+d in free:
                rec(free-{x,x+d},ds-{d},targets|(1<<(x+d)))
    rec(set(range(2*k)),set(range(1,k+1)),0)
    return sets

def other(unused,now=0):
    if not unused:return 1
    opts=unused&~now
    total=0
    while opts:
        bit=opts&-opts
        total+=other(unused^bit,(now|bit)<<1)
        opts^=bit
    return total

def check_paths(K=12):
    # Count choices for the three independent variables in (494), rejecting
    # all collisions. Test both partitions for every successful choice.
    total=ok=works=0
    for d in range(1,K+1):
        for x in range(2*K):
            for y in range(x+1,2*K):
                if (x+y+d)%2:continue
                yes=False
                for h in range(x%2,2*K-d,2):
                    for X in range(x%2,2*K,2):
                        for Y in range(y%2,2*K,2):
                            total+=1
                            a=[x,(x+X)//2,X,(X+h)//2,h,h+d,(h+d+Y)//2,Y,(Y+y)//2,y]
                            if len(set(a))!=10:continue
                            q=[abs(v-u) for u,v in zip(a,a[1:])]
                            if len(set(q))!=5:continue
                            assert q[4]==d and max(q)<=K and min(q)>0
                            assert len(set(q[::2]))==5 and len(set(q[1::2]))==4
                            assert set(q[::2])==set(q[1::2])|{d}
                            ok+=1
                            yes=True
                assert yes,(K,x,y,d)
                works+=1
    print('Path test k',K,'prescribed triples',works,'variable choices',total,'valid paths',ok)

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--last',type=int,choices=[13,17],default=17)
    p.add_argument('--sign',type=int,choices=[17,21],default=17)
    o=p.parse_args()
    direct_tabs={}
    for k in range(1,10):
        tab=direct(k)
        if k>=2:assert all(t%2==0 for t in tab.values())
        w=sum(t*other(m) for m,t in tab.items())
        direct_tabs[k]=(sum(tab.values()),w)
        print('direct',k,'sets',len(tab),'pairings',sum(tab.values()),'weighted',w,
              'multiplicities',sorted(Counter(tab.values()).items()))
    check_paths()
    ncount=dict(tuple(map(int,row.split())) for row in lines('counts'))
    sign=dict(tuple(map(int,row.split())) for row in lines('pair-sign')[1:])
    assert sorted(sign)==list(range(1,18))
    if o.sign>17:
        b=dict(tuple(map(int,row.split())) for row in lines('pair-sign21')[1:])
        assert sorted(b)==list(range(1,22)) and all(b[k]==v for k,v in sign.items())
        sign=b
    picked={1:(1,1)}
    for name in ['pair-count']+(['pair-count17'] if o.last>13 else []):
        for row in lines(name)[1:]:
            k,pr,x,y=map(int,row.split())
            assert k not in picked and x==sign[k] and 0<x<=y<=x*factorial(k)
            assert y%2==0 and pr>0
            picked[k]=(x,y)
    for k,x in sign.items():
        assert (x==0)==(k%4>=2) and (k==1 or x%2==0)
        if k<=o.last and not x:picked[k]=(0,0)
    assert sorted(picked)==list(range(1,o.last+1))
    assert all(picked[k]==v for k,v in direct_tabs.items())
    group={}
    for name in ['group-extend','group-extend11']:
        for row in lines(name)[1:]:
            k,i,*v=map(int,row.split())
            if i==k:
                assert v[0]==sign[k]
                group[k]=sum(v)
    for row in lines('group-sums')[1:]:
        t,k,n,_,a,_=row.split()
        if t=='all' and int(n)==2*int(k):
            k=int(k)
            if k in group:assert group[k]==int(a)
            group[k]=int(a)
    print('k S(k) full_count S_root/k single_probability_root full_probability_root')
    for k,x in sign.items():
        if not x:continue
        if k<=o.last:
            h,y=picked[k]
            assert h==x
            print(k,x,y,*[decimal(z,13) for z in
                (root(x,k**k,k),root(x,group[k],k),root(y,ncount[2*k],k))])
        else:
            print(k,x,'-',decimal(root(x,k**k,k),13),'-','-')
    print('Verified weighted counts to',o.last,'and sign sums to',o.sign)

if __name__=='__main__':main()
