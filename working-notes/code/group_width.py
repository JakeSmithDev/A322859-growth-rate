"""Check the integer rectangle sums and the even-odd formulas."""
from pathlib import Path
from itertools import permutations,combinations
from fractions import Fraction as F
import json
from math import comb,factorial
from certify import decimal,show

DATA=Path('data')
def lines(file):
    return (DATA/(file+'.txt')).read_text(encoding='ascii').splitlines()

def read():
    blocks={}
    for s in lines('block-stats'):
        if s.startswith('k '):
            k,m,x,y,z=map(int,s.split()[1::2])
            blocks[k]=(m,y,z)
    diag={int(x.split()[0]):int(x.split()[-1]) for x in lines('diagonal-read18') if x[0].isdigit()}
    inp=iter(lines('group-sums'))
    assert next(inp).startswith('Kind k n')
    sums={}
    small=0
    for k in range(4,19):
        f=factorial(k)
        tab=[]
        for n in range(k,2*k+1+(k<18)):
            b=next(inp).split()
            assert b[:3]==['width',str(k),str(n)]
            m,y,z=map(int,b[3:])
            assert m==comb(n-2,k-2) and m<=y<=m*f and y*y<=m*z<=m*f*y
            tab.append((m,y,z))
            allsets=tuple(sum((n-w+1)*v[i] for w,v in enumerate(tab,k)) for i in range(3))
            s=next(inp).split()
            assert s[:3]==['all',str(k),str(n)] and tuple(map(int,s[3:]))==allsets
            assert allsets[0]==comb(n,k)
            sums[k,n]=allsets
            if n==2*k:assert allsets==blocks[k]
            if n==k:assert allsets==(1,diag[k],diag[k]**2)
            if k<=5:
                v=[sum(len(set(x-i for i,x in enumerate(p)))==k for p in permutations(S))
                    for S in combinations(range(n),k)]
                assert (len(v),sum(v),sum(x*x for x in v))==allsets
                small+=1
    assert next(inp,None) is None
    print('Verified',len(sums),'width sums and translated totals,',len(blocks),
          'even-size comparisons,',len(blocks),'diagonal counts,',small,'direct sums.')
    return sums

def test(tab,counts,last=36):
    g=json.loads((DATA/'group-small.json').read_text(encoding='ascii'))
    A=F(sum(g['A']),g['den'])
    B=F(sum(g['B'][::2])-sum(g['B'][1::2]),g['den'])
    eta,prob=1/(2*B),1/A
    error=F(12,10**22)
    lo,hi=1-error,1+error
    show('eta',(eta*lo,eta*hi),22)
    show('extension',(prob*lo,prob*hi),22)
    row=next(s for s in lines('group-check') if s.startswith('rate ['))
    alpha,beta=map(F,row[6:-1].split(', '))
    assert max(alpha/(eta*hi)**2,prob*lo)<min(beta/(eta*lo)**2,prob*hi)
    print('n longer_probability shorter_probability ratio joint_vs_independent longer_scaled shorter_scaled')
    for n in range(8,last+1):
        a,b=(n+1)//2,n//2
        m=factorial(n)
        x=F(tab[a,n][1]*factorial(b),m)
        y=F(tab[b,n][1]*factorial(a),m)
        z=F(counts[n],m)/(x*y)
        assert 0<x<=y<=1
        if a==b:assert x==y
        print(n,*[decimal(v,13) for v in
                  (x,y,x/y,z,x*eta**(a-b)/alpha**a,y/eta**(a-b)/alpha**b)])
    print('The two scaled columns use rational trial values and the lower printed endpoint for alpha.')

if __name__=='__main__':
    test(read(),dict(tuple(map(int,x.split())) for x in lines('counts')))
