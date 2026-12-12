"""Rational certificate for mean, deletion probability and insertion variance."""
import argparse
from pathlib import Path
import json
from fractions import Fraction as F
from flint import fmpq_poly as P
from mixed_response import (apply,proj,generate,read_t,integral,frac,raw,decode,
                            rev,bound,split,multiply)
from certify import decimal,show,require

DATA=Path('data')

def signed(g,t):
    # On a parity difference there is no column and no gauge.
    A,B,H=g
    U,Y,S=split(t)
    require(all(p.is_zero() for p in Y),'difference has a column term')
    s=proj(A*U,B,H)[3:]
    r=proj(A,B,multiply(H,S))[0]
    return [U+r,P([]),P([])]+[p+q for p,q in zip(S,s)]

def dot(t,z):
    v=list(map(integral,multiply(t,z)))
    return frac(v[0]+(v[1]+v[2])/2+sum(v[3:]))

def inputs():
    d=raw('refined.json')
    A,B,L,M=[decode(d[k],d['den']) for k in 'ABLM']
    H=[L,M,rev(L)]
    g=(A,[B,rev(B)],H)
    a=proj(A*L,[B*L,rev(B)*M],H)
    r,c,q=split(a)
    mean=frac(integral(r))
    assert frac(sum(map(integral,c))/2)==mean==frac(sum(map(integral,q)))
    rowcols=[r]+c+[P([])]*3
    plus=a[:3]+[q[0]+c[0]/2,q[1]+c[1]/2,q[2]+rev(r)]
    minus=[P([])]*3+[c[0]/2,c[1]/2,P([])]
    return g,plus,minus,mean,dot(rowcols,rowcols)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--file',type=Path,default=DATA/'insertion.json')
    p.add_argument('--export',type=Path)
    p.add_argument('--degree',type=int,default=30)
    p.add_argument('--places',type=int,default=26)
    args=p.parse_args()
    g,plus,minus,w,l2=inputs()
    if args.export:
        v={}
        for name,f,op in [('average',plus,apply),('difference',minus,signed)]:
            v[name]=generate(args.degree,args.places,g,f,op)
        args.export.write_text(json.dumps(v,indent=1)+'\n',encoding='ascii')
    else:v=json.loads(args.file.read_text(encoding='ascii'))
    rad=F(5,10**20)
    show('w',(w-rad,w+rad),24)
    row=next(q for q in (DATA/'certify-deep.txt').read_text(encoding='ascii').splitlines()
                      if q.startswith('exp(sup Phi) ['))
    lo,hi=map(F,row.split('[')[1].rstrip(']').split(', '))
    dl,dh=(w-rad)/hi,(w+rad)/lo
    show('d',(dl,dh),24)
    q=F(0)
    norm=F(0)
    res=F(0)
    for name,f,op in [('average',plus,apply),('difference',minus,signed)]:
        t=read_t(v[name])
        kt=op(g,t)
        diff=[a-b for a,b in zip(f,kt)]
        e=max(map(bound,diff))
        print(name,'degree',max(h.degree() for h in t),
              'sup residual <=',decimal(e,30,True))
        norm+=dot(t,t)
        res+=dot(diff,diff)
        q+=2*dot(t,f)-dot(t,kt)
    require(0<norm<4 and 0<=res<F(1,10**24),'inverse trial')
    require(0<l2<2,'label norm')
    print('solution norm squared <=',decimal(norm,19,True))
    print('residual norm squared <=',decimal(res,34,True))
    print('trial label norm squared',decimal(l2,24))
    print('trial quadratic response',decimal(q,24))
    err=F(2,10**18)
    var=w+l2-q
    show('sigma^2',(var-err,var+err),23)
    for tag,u,v in [('w',w-rad,w+rad),('d',dl,dh),('sigma^2',var-err,var+err)]:
        r=round(u,16)
        require(r==round(v,16),tag+' rounding')
        print(tag,'rounded',decimal(r,16))
    print('All insertion integral checks passed.')

if __name__=='__main__':main()
