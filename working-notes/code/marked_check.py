"""Error accounting for the mixed endpoint quadrature, standard library.
The preceding validations of the trial arrays are separate.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import zip_longest
from math import prod
import json
from certify import show,decimal,add,scale,product,require
from quadrature_check import CHOSEN
ROOT=Path(__file__).resolve().parents[1]
def raw(name):return json.loads((ROOT/'data'/name).read_text(encoding='ascii'))
class Poly:
    def __init__(self,v):self.v=v
    def __add__(self,y):return Poly(add(self.v,y.v if isinstance(y,Poly) else [y]))
    def __mul__(self,y):
        return Poly(product(self.v,y.v) if isinstance(y,Poly) else scale(self.v,y))
    __radd__=__add__
    __rmul__=__mul__
def envelope(g,l,a,b):
    w=g*b+a*a+8*g*a
    first=25*l*b+8*l*a
    da=2*(10*l*a+25*l*l*a+4*l*l*g)
    dd=4*l*l
    d=5*l*a+2*l*g
    bb=25*a*a+8*g*a+2*(25*d*a+4*d*g)+25*d*d
    return F(1,16)*(2*w+first+2*da+dd+bb)
def degrees():
    p=raw('refined.json')
    def comp(q,arr):return Poly([F(max(map(abs,row)),q['den']) for row in zip_longest(*arr,fillvalue=0)])
    g=comp(p,[p['A']])*comp(p,[p['B']])*comp(p,[p['L'],p['M']])
    q=raw('parity.json')
    t=sum(comp(q,[q[m][k] for m in ('even','odd') for k in select]) for select in ['U','VW'])
    u=raw('mixed.json')
    W=u['coefficients']
    second=comp(u,W[0:1])+comp(u,W[1:3])+comp(u,W[3:])
    a=g*t
    b=g*(t*t+second)
    h=raw('degree.json')
    v=[[F(x) for x in h[key]] for key in ('S','G','J','U')]
    l=Poly([max(x+y+(F(1,4) if i==0 else 0),z,r)
            for i,(x,y,z,r) in enumerate(zip_longest(*v,fillvalue=0))])
    return envelope(g,l,a,b).v
def propagated(delta):
    B=[F('1.3'),F('2.7'),F('4.5'),F('20')]
    return envelope(*[x+y for x,y in zip(B,delta)])-envelope(*B)
def integrate(k,rules):
    w={m:prod(F(m*m,m*m-l*l) for l in k if l!=m) for m in k}
    require(sum(w.values())==1,'unit mass')
    for j in range(1,len(k)):
        require(sum(t/m**(2*j) for m,t in w.items())==0,'moment')
    return sum(w[m]*rules[m] for m in k),sum(map(abs,w.values()))
def read(path):
    out={}
    for line in path.read_text(encoding='ascii').splitlines():
        words=line.split()
        if words[:1]==['scale']:require(int(words[1])==2**56,'scale')
        if words[:1]!=['result']:continue
        m,x,y=map(int,words[1:4])
        require(y==32*(2**56*4*m)**4 and m not in out,'grid entry')
        out[m]=F(x,y)
    return out
def main():
    S=2**56
    cube=read(ROOT/'data/marked-grid.txt')
    require(sorted(cube)==CHOSEN,'grids')
    for j in (4,8,12,16,18,19):
        v,W=integrate(CHOSEN[:j],cube)
        print('grids',j,'estimate',decimal(v,20))
    tail=sum(degrees()[34:])
    e0=propagated(list(map(F,('2e-21','7e-18','2e-16','3e-13'))))
    e1=propagated([F(1,S)+x for x in (0,F('14e-18'),0,0)])
    for name,b in [('weight sum',W),('tail',tail),('input error',e0),('grid error',e1)]:
        print(name,'<=',decimal(b,26,True))
    error=e0+tail+W*(e1+tail)
    print('absolute error <=',decimal(error,24,True))
    show('second difference',(v-error,v+error),18)
    require(v>error,'positive result')
if __name__=='__main__':main()
