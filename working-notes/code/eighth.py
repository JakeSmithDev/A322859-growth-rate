"""Rigorous integrals for the order-six oscillation, using standard Python.

All cell coordinates are specified in eighths. On a triangle 0<=Y<=X<=1
every trial polynomial has argument affine in X, Y or X-Y.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb,factorial,lcm
from pathlib import Path
import json
from certify import cheb,product,show,require

DATA=Path(__file__).resolve().parents[1]/'data'

@lru_cache(None)
def factorials(n):
    return [factorial(i) for i in range(n+1)]

def unit(p):
    D=lcm(*range(1,len(p)+1))
    return F(sum(x*(D//(i+1)) for i,x in enumerate(p)),D)

def triangle(p,q,r):
    # int_{0<Y<X<1} p(X)q(Y)r(X-Y) dY dX
    n=len(q)+len(r)-1
    f=factorials(n)
    h=product([x*f[j] for j,x in enumerate(q)],[x*f[j] for j,x in enumerate(r)])
    h=[0]+[x*(f[n]//f[j+1]) for j,x in enumerate(h)]
    return unit(product(p,h))/f[n]

def aff(a,b=0,c=0):
    return (a,b,c)
def scale(v,t):
    return tuple(t*x for x in v)
def add(x,y):
    return tuple(u+v for u,v in zip(x,y))

def factors(trial,uniform=False):
    Q=trial['den']
    polys={k:[int(c) for c in cheb(trial[k],1)] for k in 'ABLM'}
    d=max(len(p)-1 for p in polys.values())
    D=Q*8**d
    @lru_cache(None)
    def subst(k,a,b):
        require(0<=a<=8 and 0<=a+b<=8,'panel crossing')
        p=polys[k]
        return [b**j*sum(c*comb(i,j)*a**(i-j)*8**(d-i) for i,c in enumerate(p) if i>=j)
                for j in range(d+1 if b else 1)]
    def poly(k,v):
        a,b,c=v
        if c==0:t=0
        elif b==0:t,b=1,c
        else:
            require(b==-c,'nonseparable linear form')
            t=2
        center=2*a+b
        if k=='B' and center>16:a,b=16-a,-b
        if k=='H':
            if center<0:k,a='L',a+8
            elif center>16:k,a,b='L',16-a,-b
            else:k='M'
        return t,subst(k,a,b)
    def cell(points,two=False):
        if uniform:return F(1,2) if two else F(1)
        p=[[1],[1],[1]]
        for x,y in points:
            v=scale(y,2)
            for k,u in [('A',x),('B',v),('H',add(v,scale(x,-1)))]:
                t,h=poly(k,u)
                p[t]=product(p[t],h)
        if not two:require(p[1:]==[[1],[1]],'not a line')
        val=triangle(*p) if two else unit(p[0])
        return val/D**(3*len(points))
    return cell

def evaluate(cell):
    def line(points):
        # Each cell has fixed x and y=(j+shift+X)/8.
        s=F(0)
        for j in range(8):
            if all(0<=j+y<8 for x,y in points):
                s+=cell([(aff(x),aff(j+y,1)) for x,y in points])/8
        return s
    def block(rows,cols):
        return line(list(zip(rows,cols)))
    B=block([0,4,8,4,2,4,2],[0,1,2,0,0,2,1])
    C=[]
    G=[]
    for h1,h2 in [(8,0),(0,8)]:
        t=(h2-4)//2
        c=block([4,4,0,2,h1,2,h2],[0,t,-1,0,0,-1,t])
        g=block([2,2,4,0],[1,0,1,0])*block([4,4,h1,h2],[0,t,0,t])
        C.append(c)
        G.append(g)
    require(G[0]==G[1],'chain symmetry')
    # D1 uses t and l. D2 uses t and u/2.
    def square(kind):
        val=F(0)
        for i in (range(6) if kind==1 else range(2,8)):
            for j in (range(7) if kind==1 else range(1,4)):
                for flip in (0,1):
                    # X>=Y. For flip=0 the t fraction is X, hence l-t is
                    # in eighths from j-i-1 to j-i. The endpoints have zero area.
                    if kind==1 and not (0<=j-i+flip<=2):continue
                    t=aff(i,1-flip,flip)
                    l=aff(j,flip,1-flip)
                    if kind==1:
                        u=add(aff(4),scale(add(l,scale(t,-1)),2))
                        y=[t,add(t,aff(2)),l,add(l,aff(1)),add(l,aff(1)),t,l,add(t,aff(2))]
                    else:
                        u=scale(l,2)
                        y=[add(t,aff(v)) for v in (0,-2,-1,-1,-2,-2,0,0)]
                    v=add(u,aff(-2))
                    x=[aff(4),aff(4),v,u,v,aff(0),u,aff(8)]
                    val+=cell(list(zip(x,y)),True)*kind/64
        return val
    D1=square(1)
    D2=square(2)
    return (B,*C,G[0],D1,D2)

def combine(vals):
    B,C1,C2,G,D1,D2=vals
    return (4*B+2*(C1+C2)-G-D1-D2,C1+C2-G/2)

def main():
    trial=json.loads((DATA/'refined.json').read_text(encoding='ascii'))
    areas=evaluate(factors(trial,True))
    print('Uniform values',*areas)
    print('Uniform cos and sin',*combine(areas))
    print('Trial denominator',trial['den'])
    vals=evaluate(factors(trial))
    d=F(2,10**21)
    errors=[]
    for name,x,k in zip(['B','C1','C2','G','D1','D2'],vals,[7,7,7,8,8,8]):
        er=d*k*F(13,10)**(k-1)
        errors.append(er)
        show(name,(x-er,x+er),21)
    U,V=combine(vals)
    eu=4*errors[0]+2*sum(errors[1:3])+sum(errors[3:])
    ev=sum(errors[1:3])+errors[3]/2
    require(U>eu and V>ev,'eighth-root amplitudes')
    show('eighth cosine',(U-eu,U+eu),21)
    show('eighth sine',(V-ev,V+ev),21)
    print('Both order-six amplitudes are positive.')

if __name__=='__main__':main()
