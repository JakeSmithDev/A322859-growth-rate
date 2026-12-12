"""Exact polynomial comparisons for the locations of the extrema.
All intervals come from rational Bernstein coefficients on the stated panels.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
from certify import cheb,rev,add,product,scale,interval,show,require

def deriv(p):return [j*x for j,x in enumerate(p) if j]
def restrict(p,a,b):
    return [sum(c*comb(i,j)*a**(i-j) for i,c in enumerate(p) if i>=j)*(b-a)**j
            for j in range(len(p))]
def box(name,p,low,high,a=F(0),b=F(1)):
    lo,hi=interval(restrict(p,a,b))
    show(name,(lo,hi),12)
    require(F(low)<lo and hi<F(high),name+' containment')
def main():
    d=json.loads((Path(__file__).resolve().parents[1]/'data/refined.json').read_text(encoding='ascii'))
    A,B,L,M=[cheb(d[x],d['den']) for x in ('A','B','L','M')]
    require(A==rev(A) and M==rev(M),'reflection')
    for j,p in zip('ABLM',[A,B,L,M]):
        box("derivative "+j,deriv(p),'-1','1')
    box("derivative A sharp",deriv(A),'-.36','.36')
    box("derivative B sharp",deriv(B),'-.01','.9')
    box("derivative M sharp",deriv(M),'-.081','.081')
    box("L'+0.48 L",add(deriv(L),scale(L,F('0.48'))),'-1','-.004')
    box("B L derivative",deriv(product(B,L)),'-1','-.01')
    box("A first tenth increasing",deriv(A),'.28','.36',F(0),F('.1'))
    box("A central range",A,'.98','1.05',F('.1'),F('.9'))
    box("B first tenth increasing",deriv(B),'.8','.9',F(0),F('.1'))
    box("B upper portion",B,'1.42','1.88',F('.1'),F(1))
    box("B central derivative",deriv(B),'.43','.8',F('.4'),F('.6'))
    box("M outside",M,'.5203','.54',F(0),F('.4'))
    box("M at center",M,'.5194','.5195',F('.5'),F('.5'))
    box("A zero",A,'.95','.96',F(0),F(0))
    box("B zero",B,'1.33','1.34',F(0),F(0))
    box("L zero",L,'.99','1.01',F(0),F(0))
    print("All shape comparisons passed.")
if __name__=='__main__':main()
