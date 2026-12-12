"""Bound degree components on triangles of the continuum kernels.

All bounds and exports are exact rational. Optional display in scientific
notation is for checking sizes. The joint orientation and parity signs for
the reflected panels are restored before bounding each contribution.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb,lcm
from pathlib import Path
import json
import argparse
from green import ROOT,types,weights,kernel,moment
from green_check import get_trials,upper_sqrt
from fredholm import plus,scale,Trial
from certify import decimal,require

def loaded(raw):
    # map (family1,family2,mirror,parity_relation) to real unweighted
    # polynomial on the upper triangle, denominator raw['scale'].
    sol={}
    for name in ('base','full','diff'):
        up={sign:get_trials(raw,name,sign)[0] for sign in (1,-1)}
        tags=types(name)
        out={}
        for i,x in enumerate(tags):
            for j,y in enumerate(tags):
                # The arrays from get_trials have denominator 2*scale.
                for sign in (1,-1):
                    J=plus(up[1][i,j],up[-1][i,j],sign)
                    out[x,y,sign]={k:v//weights(name)[j] for k,v in J.items()}
                    require(all(v%weights(name)[j]==0 for v in J.values()),'kernel conversion')
        sol[name]=out
    return sol

def physical(raw):
    sol=loaded(raw)
    data={}
    for (x,y,sg),p in sol['full'].items():
        for parity in (1,-1):
            M=plus(p,sol['diff'].get((x,y,sg),{}),parity)
            z=(x,y,sg,parity)
            if x[0]!='s' and y[0]!='s':
                S=sol['base'][x,y,sg]
                data['S',*z]=S
                data['G',*z]=plus(plus(M,S,-1),{(0,0):raw['scale']//4})
                data['A',*z]=M
            else:
                data['J' if x[0]==y[0] else 'U',*z]=M
    return data

def cheb_halves(p):
    # Absolute Chebyshev coefficients after restricting to either half.
    def coeffs(poly):
        out=[F(0)]*len(poly)
        for j,a in enumerate(poly):
            for k in range(0,j+1):
                out[k]+=a*comb(2*j,j+k)*int(1+(k>0))/4**j
        return list(map(abs,out))
    from certify import rev
    return [coeffs([z/2**i for i,z in enumerate(q)]) for q in (p,rev(p))]
def profile_degrees(trial):
    # Take maxima over half-panels, then multiply the nonnegative bounds.
    from certify import product as multiply
    A,B,L,M=[cheb_halves(trial.q[q]) for q in 'ABLM']
    bound=lambda x:[max(row) for row in zip(*x)]
    return multiply(multiply(bound(A),bound(B)),bound(L+M))

def analytic_distance():
    def load(name):
        d=json.loads((ROOT/'data'/name).read_text(encoding='ascii'))
        return [[F(x,d['den']) for x in d[key]] for key in 'ABLM']
    high=load('edge.json')
    low=load('refined.json')
    require(high[0][0]==low[0][0]==1,'common gauge')
    err=[]
    for key,p,q in zip('ABLM',high,low):
        val=sum(abs(x-y) for x,y in zip(p,q+[0]*(len(p)-len(q))))
        print(key,'coefficient distance <=',decimal(val,30,True))
        err.append(val)
    require(max(err)<F(12,10**23),'factor distance')

def degrees(P,S):
    if not P:return [F(0)]
    n=max(i+j for i,j in P)
    L=lcm(*range(1,2*n+3))
    ss=[0]*(n+1)
    for a in range(n+1):
        v=[0]*(n+1)
        for (i,j),z in P.items():
            if i>=a:v[i+j]+=z*moment(i,a,0,L)
        for b in range(n+1-a):
            s=sum(v[k]*moment(k-a,b,2*a+1,L) for k in range(a+b,n+1))
            ss[a+b]+=s*s*(2*a+1)*(2*a+2*b+2)
    return [upper_sqrt(2*s,(L*L*S)**2,52)*comb(k+2,2) for k,s in enumerate(ss)]

def bounds(raw,trial):
    maxima={}
    def add(tag,p,den):
        out=maxima.setdefault(tag,[F(0)]*80)
        for k,x in enumerate(degrees(p,den)):
            if out[k]<x:out[k]=x
    maxima['g']=profile_degrees(trial)
    seen=set()
    for (tag,x,y,m,e),poly in physical(raw).items():
        if tag=='A':continue
        key=tag,x,y,m
        if key in seen and ('c' in x or 'c' in y or tag=='S'):continue
        add(tag,poly,raw['scale'])
        seen.add(key)
    for tag,profile0 in maxima.items():
        print('kernel',tag,'absolute degree sum <=',decimal(sum(profile0),10,True),flush=True)
        print(' '.join('%.3g'%float(x) for x in profile0[:28]))
    return maxima

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--trial',type=Path,default=ROOT/'data/green.json')
    parser.add_argument('--save',type=Path)
    o=parser.parse_args()
    raw=json.loads(o.trial.read_text(encoding='ascii'))
    T=Trial(ROOT/'data/refined.json')
    analytic_distance()
    data=bounds(raw,T)
    if o.save:
        out={key:[decimal(y,46,True) for y in v] for key,v in data.items()}
        o.save.write_text(json.dumps(out,indent=2)+'\n',encoding='ascii')
if __name__=='__main__':main()
