"""Verify trial factors for continuum V(u,v). Standard library only.
The arithmetic is rational throughout. Running on all the supplied trials
is not necessary for checking the independent A322859 certificate.
"""
from fractions import Fraction as Q
from math import factorial,gcd
from pathlib import Path
import argparse
import json
from certify import add,rev,product,require,show,decimal
from edge import powers,bound_abs,log_near_one

def check(t,*,return_gap=False):
    u,v,S=map(t.get,['u','v','den'])
    require(all(type(x) is int for x in (u,v,S)) and u>=v>=1 and S>0,'parameters')
    d=len(t['A'][0])-1
    print('pair',u,v,'degree',d,'primitive' if gcd(u,v)==1 else 'continuum only',flush=True)
    def panel_set(key,size,stretch):
        seq=t[key]
        require(len(seq)==size and d>=1,'wrong number of panels')
        require(all(len(q)==d+1 and all(type(z) is int for z in q) for q in seq),'coefficient list')
        low=Q(min(q[0]-sum(map(abs,q[1:])) for q in seq),S)
        require(low>0,'negative range bound')
        slope=Q(2*stretch*max(sum(i*i*abs(z) for i,z in enumerate(q)) for q in seq),S)
        p=list(map(powers,seq))
        require(all(sum(a)==b[0] for a,b in zip(p,p[1:])),'join')
        return p,low,slope/low
    A,amin,sa=panel_set('A',v,v)
    B,bmin,sb=panel_set('B',u,u)
    H,hmin,sh=panel_set('H',u+v,1)
    require(H[0][0]==S and sum(H[-1])==S,'score endpoints')
    gmin=amin*bmin*hmin
    print('g lower',decimal(gmin,9),'H lower',decimal(hmin,9),
          'log slopes <=',*(decimal(s,9,True) for s in (sa,sb,sh)))
    f=[factorial(i) for i in range(2*d+2)]
    F=f[-1]
    def correlate(p,q):
        # Integrate a power times a reflected power by factorial convolution.
        left=[x*f[i] for i,x in enumerate(p)]
        right=[x*f[i] for i,x in enumerate(rev(q))]
        return rev([0]+[x*(F//f[i+1]) for i,x in enumerate(product(left,right))])
    R=[[0] for _ in A]
    C=[[0] for _ in B]
    D=[[0] for _ in H]
    # For panel pair i,j the two score panels meet at the main diagonal.
    for j,q in enumerate(B):
        for i,p in enumerate(A):
            k=v+j-i
            R[i]=add(R[i],add(correlate(H[k],q),rev(correlate(q,H[k-1]))))
            C[j]=add(C[j],add(correlate(rev(H[k-1]),p),rev(correlate(p,rev(H[k])))))
            D[k]=add(D[k],correlate(p,q))
            D[k-1]=add(D[k-1],rev(correlate(q,p)))
    def test(sequence,cross,step,vacancy):
        denom=step*F*S**3
        err=Q(0)
        mass=Q(0)
        for p,q in zip(sequence,cross):
            poly=product(p,q)
            mass+=sum(Q(z,i+1) for i,z in enumerate(poly))
            if vacancy:poly=add(poly,[z*step*F*S**2 for z in p])
            err=max(err,bound_abs(add(poly,[-denom]))/denom)
        return err,mass
    e1,m1=test(A,R,u,False)
    e2,m2=test(B,C,v,False)
    e3,m3=test(H,D,u*v,True)
    require(m1==m2==m3,'three different masses')
    e=max(e1,e2,e3)
    print('residuals <=',*(decimal(x,50,True) for x in (e1,e2,e3)))
    vacancy=1+Q(3,u)
    require(3*e<gmin and vacancy*e<hmin,'repair')
    gap=(9/gmin+(u+v)*vacancy**2/hmin)*e**2
    rad=(3+(sa+sb+(u*u+v*v)*sh)/2)*e+gap
    require(rad<Q(1,4),'too large an error')
    w=Q(S*S,sum(A[-1])*sum(B[-1]))
    print('log error radius <=',decimal(rad,53,True))
    lo,hi=w*(1-2*rad),w*(1+2*rad)
    show('exp(V)',(lo,hi),44)
    if abs((w-1)/(w+1))<Q(1,4):
        a,b=log_near_one(w,48)
        show('V',(a-rad,b+rad),44)
    if return_gap:return gap
    return lo,hi

def main():
    p=argparse.ArgumentParser()
    p.add_argument('file',nargs='?',type=Path,default=Path(__file__).resolve().parents[1]/'data/rates.json')
    p.add_argument('--only',help='restrict to u,v')
    args=p.parse_args()
    rows=json.loads(args.file.read_text(encoding='ascii'))
    if args.only:
        u,v=map(int,args.only.split(','))
        rows=[x for x in rows if (x['u'],x['v'])==(u,v)]
    require(len(rows)>0,'no entries')
    for trial in rows:check(trial)
if __name__=='__main__':main()
