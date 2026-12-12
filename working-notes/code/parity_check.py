"""Exact tests for the first parity correction. Standard library only."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
from certify import cheb,product,interval,add,scale,rev,show,require

def corr(p,q):
    # q(t+x) = rev(q)((1-t)-x). Integrate x^i ((1-t)-x)^j.
    r=[F(0)]*(len(p)+len(q))
    q=rev(q)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            r[i+j+1]+=a*b/((i+j+1)*comb(i+j,i))
    return rev(r)

def mix(p,s):
    return scale(add(p,scale(rev(p),s)),F(1,2))

def diff(p,q):
    return add(p,scale(q,-1))

def main():
    folder=Path(__file__).resolve().parents[1]/'data'
    g=json.loads((folder/'refined.json').read_text(encoding='ascii'))
    h=json.loads((folder/'parity.json').read_text(encoding='ascii'))
    A,B,L,M=[cheb(g[k],g['den']) for k in 'ABLM']
    require(A==rev(A) and M==rev(M),'density symmetry')
    bounds=[interval(p) for p in (A,B,L,M)]
    for (lo,hi),(b,c) in zip(bounds,[(95,105),(133,188),(51,101),(51,101)]):
        require(lo>F(b,100) and hi<F(c,100),'trial range')
    result={}
    for key,sign in [('even',-1),('odd',1)]:
        U,V,W=[cheb(h[key][k],h['den']) for k in 'UVW']
        require(U==scale(rev(U),sign) and W==scale(rev(W),sign),'parity symmetry')
        print(key)
        for p,name in zip((U,V,W),'UVW'):
            b=interval(p)
            show('range '+name,b,12)
            require(max(map(abs,b))<8,'linear response too large')
        # U - S Y, V and W are the first and middle panels of Y.
        q=add(rev(corr(B,product(L,V))),corr(product(M,W),B))
        a=diff(U,product(A,mix(q,sign)))
        # Y - W_e - S^* U
        AU=product(A,U)
        b=diff(V,product(L,add(scale(B,sign*A[0]),scale(rev(corr(B,AU)),F(1,2)))))
        c=diff(W,product(M,add(scale(mix(B,sign),2*A[0]),mix(corr(AU,B),sign))))
        for tag,p in zip(('row','left','middle'),(a,b,c)):
            bound=interval(p)
            show(tag+' residual',bound,29)
            require(max(map(abs,bound))<F(1,10**17),'large response residual')
        result[key]=U[0]
    delta=(result['odd']-result['even'])/8
    show('trial Delta',(delta,delta),30)
    err=F(16,10**15)
    show('Delta',(delta-err,delta+err),18)
    print('All response checks passed.')

if __name__=='__main__':main()
