"""Intervals for the general sixth-order oscillation (Section 35.21).

The factors are certified by the same exact marginal checks as for the rates.
Only the Python standard library is used. Every integration cell is enclosed
by integer bounds on the three factors separately. Coordinates are stretched.
"""
from collections import defaultdict
from contextlib import redirect_stdout
from fractions import Fraction as F
from functools import lru_cache
from io import StringIO
import argparse,json
from math import comb,gcd,prod
from pathlib import Path
from certify import decimal,require
from rate_check import check
from edge import powers
from ratio_bounds import lin

DATA=Path(__file__).resolve().parents[1]/'data'
DEN=10**9
E=F(1,10**22)

def inputs(trial):
    u,v=trial['u'],trial['v']
    with redirect_stdout(StringIO()):
        gap=check(trial,return_gap=True)
    require(16*gap<E*E,'small dual gap')
    # A repair term in the gap equals 9*residual^2/g_min.
    t=trial['den']
    up={k:F(max(sum(map(abs,p)) for p in trial[k]),t) for k in 'ABH'}
    require(up['A']*up['B']<=4 and up['H']<=2,'upper bounds')
    lower=prod(F(min(p[0]-sum(map(abs,p[1:])) for p in trial[k]),t) for k in 'ABH')
    require(0<lower<=8,'trial lower bound')
    print('pair',u,v,'dual gap times 16 <=',decimal(16*gap,52,True),'D0 <=',
          decimal(up['A']*up['B'],6,True),'H0 <=',decimal(up['H'],6,True))
    return {k:list(map(powers,trial[k])) for k in 'ABH'}

class Panel:
    def __init__(self,polys,step,offset,den):
        self.length=step
        self.ps=polys
        self.lo=step*offset
        self.hi=self.lo+step*len(polys)
        d=len(polys[0])-1
        self.scales=[step**(d-i) for i in range(d+1)]
        self.den=den*step**d
        self.cache={}
    def get(self,i,j):
        pair=i,j
        if pair in self.cache:return self.cache[pair]
        if not self.lo<=i<=j<=self.hi or j-i>1:
            raise ValueError((i,j,self.lo,self.hi))
        k=min((i-self.lo)//self.length,len(self.ps)-1)
        x=i-self.lo-k*self.length
        p=self.ps[k]
        y=[z*w for z,w in zip(p,self.scales)]
        z=[x**i for i in range(len(p))]
        lo=hi=sum(t*a for t,a in zip(y,z))
        if i<j:
            for b in range(1,len(p)):
                v=sum(y[a]*comb(a,b)*z[a-b] for a in range(b,len(p)))
                if v<0:lo+=v
                else:hi+=v
            if lo<=0:
                # The shifted cosine range also holds on this interval.
                from_trial=self.safe[k]
                lo=max(lo,from_trial)
        require(0<lo<=hi,'positive factor enclosure')
        self.cache[pair]=(lo,hi)
        return lo,hi

def evaluator(trial,ps,step):
    u,v=trial['u'],trial['v']
    panels=[]
    for k,off in [('A',0),('B',0),('H',-v)]:
        p=Panel(ps[k],step,off,trial['den'])
        p.safe=[(z[0]-sum(map(abs,z[1:])))*p.scales[0] for z in trial[k]]
        panels.append(p)
    a,b,h=panels
    den=prod(p.den for p in panels)
    @lru_cache(None)
    def cell(x,X,y,Y,s,S):
        al,ah=a.get(x,X)
        bl,bh=b.get(y,Y)
        hl,hh=h.get(s,S)
        # One outward unit also covers the density error <10^-16.
        low=DEN*al*bl*hl//den-1
        high=(DEN*ah*bh*hh+den-1)//den+1
        require(low>0,'positive product enclosure')
        return low,high
    return cell

def grid(A,B,step,cell,transpose):
    require(step%4==0 and A<2*B,'active orientation')
    a=A*(step//4)
    w=B*step
    def box(x,X,y,Y,s,S):
        if transpose:
            return cell(y,Y,x,X,-S,-s)
        return cell(x,X,y,Y,s,S)
    def line(rows,cols):
        lo=hi=0
        for j in range(-min(cols),w-max(cols)):
            l=h=1
            for x,d in zip(rows,cols):
                y=j+d
                f,g=box(x,x,y,y+1,y-x,y-x+1)
                l*=f
                h*=g
            lo+=l
            hi+=h
        norm=w*DEN**len(rows)
        return F(lo,norm),F(hi,norm)
    base=line([0,2*a,4*a,2*a,a,2*a,a],[0,a,2*a,0,0,2*a,a])
    C=[]
    G=[]
    P=line([a,a,2*a,0],[a,0,a,0])
    for h1,h2 in [(4*a,0),(0,4*a)]:
        d=h2-2*a
        C.append(line([2*a,2*a,0,a,h1,a,h2],[0,d,-a,0,0,-a,d]))
        Q=line([2*a,2*a,h1,h2],[0,d,0,d])
        G.append(tuple(x*y for x,y in zip(P,Q)))
    common=max(G[0][0],G[1][0]),min(G[0][1],G[1][1])
    require(common[0]<=common[1],'square symmetry')
    def square(kind):
        def cells(t,z):
            if kind==1:
                u=2*a+z-t
                y=(t,t+2*a,z,z+a,z+a,t,z,t+2*a)
            else:
                u=z
                y=(t,t-2*a,t-a,t-a,t-2*a,t-2*a,t,t)
            x=(2*a,2*a,u-a,u,u-a,0,u,4*a)
            return tuple(zip(x,y))
        lo=hi=0
        rows=range(w-2*a) if kind==1 else range(2*a,w)
        cols=range(w-a) if kind==1 else range(a,4*a)
        for i in rows:
            for j in cols:
                for flip in (0,1):
                    if kind==1 and not (1-a<=j-i+flip<=2*a):continue
                    l=h=1
                    for (x,y),(t,z),(p,q) in zip(cells(i,j),cells(i+1,j+1),cells(i+1-flip,j+flip)):
                        f,g=box(min(x,t,p),max(x,t,p),min(y,z,q),max(y,z,q),
                                min(y-x,z-t,q-p),max(y-x,z-t,q-p))
                        l*=f
                        h*=g
                    lo+=l
                    hi+=h
        norm=2*A*w*(w if kind==1 else step)*DEN**8
        return F(lo,norm),F(hi,norm)
    return base,*C,common,square(1),square(2)

def weights(vals):
    b,x,y,g,w,z=vals
    return (lin((4,b),(2,x),(2,y),(-1,g),(-1,w),(-1,z)),
            lin((1,x),(1,y),(F(-1,2),g)))

def check_uniform(A,B,step):
    vals=grid(A,B,step,lambda *args:(DEN,DEN),False)
    t=F(A,4*B)
    width=1-2*t
    # Area of [0,1-2t] x [0,1-t] cut at -t<=y-x<=2t.
    valley=max(0,1-3*t)
    areas=(width,width,valley,width*(1-t),(width*(1-t)-valley**2)/A,F(3,4)*width)
    require(vals==tuple((z,z) for z in areas),'uniform integrals')
    return tuple(x[0] for x in weights(vals))

def run(trials):
    seen=set()
    totals=defaultdict(int)
    floors=[]
    for trial in trials:
        u,v=trial['u'],trial['v']
        if u>=10:continue
        ps=inputs(trial)
        for A,B in [(v,u)]+([(u,v)] if u!=v and u<2*v else []):
            seen.add((A,B))
            uniform=check_uniform(A,B,4)
            print('orientation',A,B,'uniform U,V',*uniform)
            for step in (4,8,16,32,64,128,256):
                cell=evaluator(trial,ps,step)
                vals=grid(A,B,step,cell,A>B)
                x,y=weights(vals)
                cell.cache_clear()
                print('  mesh',step,'U',decimal(x[0],8),decimal(x[1],8,True),
                      'V',decimal(y[0],8),decimal(y[1],8,True))
                if x[0]>0 and y[0]>0:break
            else:raise ArithmeticError(('no sign proof',A,B))
            totals[step]+=1
            floors.append((x[0],y[0]))
            for name,(lo,hi) in zip(['B','C1','C2','G','D1','D2'],vals):
                print(' ',name,decimal(lo,8),decimal(hi,8,True))
            print('  passed',A,B,flush=True)
    expected={(a,b) for a in range(1,10) for b in range(1,10) if a<2*b and gcd(a,b)==1}
    if seen!=expected:raise ArithmeticError(('missing',sorted(expected-seen)))
    print('Mesh totals',sorted(totals.items()))
    print('Orientations',len(seen),'U >=',decimal(min(x for x,y in floors),8),
          'V >=',decimal(min(y for x,y in floors),8))
    print('All sixth-order sign and area checks passed.')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--trials',type=Path,default=DATA/'rates.json')
    run(json.loads(p.parse_args().trials.read_text(encoding='ascii')))
