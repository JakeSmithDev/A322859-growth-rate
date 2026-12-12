"""Construct polynomial trial functions for (74), independent of counts."""
from pathlib import Path
import argparse,json
from mpmath import mp
from refine import collocation
from certify import cheb

def trial(data,degree=32,digits=28):
    S,x,corr,coeff=collocation(degree,digits)
    def evals(name):
        a=cheb(data[name],data["den"])
        p=[mp.mpf(v.numerator)/v.denominator for v in a]
        return [int(mp.nint(mp.polyval(p[::-1],t)*S)) for t in x]
    A,B,L,M=map(evals,'ABLM')
    endpoint=int(mp.nint(sum(mp.mpf(v)*(-1)**j for j,v in enumerate(data['A']))*S/data['den']))
    def mul(a,b):return [r*s//S for r,s in zip(a,b)]
    def mix(a,sign):return [(x+sign*y)//2 for x,y in zip(a,a[::-1])]
    def add(a,b,m=1):return [x+m*y for x,y in zip(a,b)]
    def pack(a,sign=0):
        v=coeff(a,sign==1)
        return [0 if sign==-1 and j%2==0 else c for j,c in enumerate(v)]
    ans=dict(den=10**digits)
    for e,key in [(1,'even'),(-1,'odd')]:
        sign=-e
        w0=[sign*endpoint*z//S for z in mul(B,L)]
        w1=[endpoint*z//S for z in mul(add(B,B[::-1],sign),M)]
        u=[0]*len(A)
        for k in range(240):
            Y0=add(w0,[z//2 for z in mul(L,corr(B,mul(A,u))[::-1])])
            Y1=add(w1,mul(M,mix(corr(mul(A,u),B),sign)))
            q=add(corr(B,mul(L,Y0))[::-1],corr(mul(M,Y1),B))
            new=mul(A,mix(q,sign))
            err=max(abs(y-z) for y,z in zip(u,new))
            u=new
            if err<S//10**40:break
        else:raise ArithmeticError("fixed point stalled")
        ans[key]=dict(U=pack(u,sign),V=pack(Y0),W=pack(Y1,sign))
        print('degree',degree,'digits',digits,'parity',key,'cycles',k+1,
              'U(0) numerator',sum((-1)**j*v for j,v in enumerate(ans[key]['U'])))
    return ans

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('--export',type=Path,required=True)
    a=p.parse_args()
    folder=Path(__file__).resolve().parents[1]/'data'
    witness=trial(json.loads((folder/'refined.json').read_text(encoding='ascii')))
    a.export.write_text(json.dumps(witness,indent=2)+'\n',encoding='ascii')
