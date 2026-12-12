"""Propose the symmetric factor for (476)'s entropy optimization."""
from pathlib import Path
from argparse import ArgumentParser
import json
from flint import fmpz_poly as Poly, fmpz
from polish import Solve,rev

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--degree',type=int,default=96)
    p.add_argument('--digits',type=int,default=110)
    p.add_argument('--limit',type=int,default=1600)
    p.add_argument('--export',type=Path,required=True)
    o=p.parse_args()
    d=o.degree
    a=Solve(d,o.digits)
    S=a.S
    w=[4*S//5]+[fmpz(0)]*d
    for i in range(1,o.limit+1):
        W=a.powers(w)
        Y=a.corr(W,W)+2*rev(a.corr(W,rev(W)))
        step=W*(3*S*S-W*Y)
        den=2*S*S
        u=a.cosine(Poly([(x+den//2)//den for x in step.coeffs()]),d)
        change=max(abs(x-y) for x,y in zip(w,u))
        w=u
        if i==1 or i%40==0:
            print('step',i,'max change bits',change.bit_length(),flush=True)
        if change<1000:
            print('degree',d,'scale digits',o.digits,'sweeps',i,'last change',change)
            o.export.write_text(json.dumps(dict(den=int(S),W=list(map(int,w))),indent=1)+'\n',encoding='ascii')
            return
        if change>10*S:raise ArithmeticError('divergent iteration')
    raise ArithmeticError('iteration budget exhausted')

if __name__=='__main__':main()
