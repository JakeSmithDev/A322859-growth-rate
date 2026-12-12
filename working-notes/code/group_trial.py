"""Polynomial proposal for one valid group in the parity decomposition.
python-flint is used only to produce lists for group_check.py.
"""
import argparse
import json
from pathlib import Path
from flint import fmpz_poly as Poly, fmpz
from polish import Solve,rev

def propose(t,d,places,limit):
    a=Solve(d,places)
    S=a.S
    cos=lambda p:a.cosine(p,d)
    def rounded(v,scale):
        return Poly([(z+scale//2)//scale for z in v.coeffs()])
    def step(x):
        A,B,L,M=map(a.powers,a.pieces(x))
        Y=a.corr(B,rev(L))+a.corr(M,rev(B))
        r=a.improve(A,Y+rev(Y),even=True)
        A=a.powers(r)
        C=a.corr(A,M)+rev(a.corr(rev(L),A))
        T=S if t==1 else C
        J=C if t==1 else rounded(C*C,S)
        b=cos(B+rounded(S*T-B*(S+J),2*S))
        B=a.powers(b)
        l=a.improve(L,S+a.corr(B,A))
        T=a.corr(A,rev(B))
        h=a.improve(M,S+T+rev(T),even=True)
        return r+b+l+h
    # Constant safe starting values for a first joint sweep.
    x=[]
    for j in [3,1,2,1]:
        x.extend([j*S//2]+[fmpz(0)]*d)
    for i in range(1,limit+1):
        y=step(x)
        size=max(abs(v-w) for v,w in zip(x,y))
        if i==1 or i%40==0:
            print('power',t,'step',i,'max change bits',size.bit_length(),flush=True)
        if size<1000:
            print('power',t,'degree',d,'digits',places,'cycles',i,'last change',size,flush=True)
            return a,y
        if size>10*S:raise ArithmeticError('divergent iteration')
        x=y
    raise ArithmeticError('no convergence')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--power',type=int,choices=[1,2],required=True)
    p.add_argument('--degree',type=int,default=64)
    p.add_argument('--digits',type=int,default=80)
    p.add_argument('--export',type=Path,required=True)
    p.add_argument('--limit',type=int,default=2000)
    args=p.parse_args()
    s,v=propose(args.power,args.degree,args.digits,args.limit)
    s.write_trial(v,args.export)
    data=json.loads(args.export.read_text(encoding='ascii'))
    data['power']=args.power
    args.export.write_text(json.dumps(data,indent=1)+'\n',encoding='ascii')

if __name__=='__main__':main()
