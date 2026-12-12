"""Integer witnesses for the algebraic and recurrence height bounds.
The input rho interval is printed by high_check.py. Standard library only.
"""
import argparse
import json
import math
from pathlib import Path
import sys

def require(ok,msg):
    if not ok:raise ArithmeticError(msg)

def interval(p):
    lines=p.read_text(encoding='ascii').splitlines()
    s,=[v for v in lines if v.startswith('rho [')]
    l,h=s[5:-1].split(', ')
    require(l.startswith('0.') and h.startswith('0.') and len(l)==len(h),'decimal format')
    F=10**(len(l)-2)
    lo,hi=int(l[2:]),int(h[2:])
    require(F//2<lo<hi<F and hi-lo<=10,'interval precision')
    return lo,hi,F

def cases(k):
    if k<12:return
    for b in [1,2,3,4,6,8,12,24]:
        a,c=math.lcm(6,b),math.lcm(8,b)
        B=a+c-math.gcd(a,c)
        require(B%b==0,'fiber')
        if B<=k:yield b,B,k//B

def powers(data,b,d,L):
    # Compute integer approximations to 2^L * rho^(b*j), with error <=1.
    lo,hi,F=data
    S=1<<L
    y=z=F
    out=[S]
    for i in range(1,b*d+1):
        y=y*lo//F
        z=(z*hi+F-1)//F
        if i%b==0:
            r=((y+z)*S+F)//(2*F)
            require((r-1)*F<=y*S<=z*S<=(r+1)*F,'power interval')
            out.append(r)
    return out

def rank(a):
    # A full sequence of invertible pivots modulo this number proves
    # full rank over the rationals. No primality assumption is needed.
    p=65537
    n=len(a)
    v=[[x%p for x in row] for row in a]
    for j in range(n):
        k=next((k for k in range(j,n) if math.gcd(v[k][j],p)==1),None)
        if k is None:return j
        v[k],v[j]=v[j],v[k]
        x=pow(v[j][j],-1,p)
        v[j]=[a*x%p for a in v[j]]
        for k in range(j+1,n):
            if v[k][j]!=0:
                x=v[k][j]
                v[k]=[(c-b*x)%p for c,b in zip(v[k],v[j])]
    return n

def weights(d,kind):
    if kind=='coefficient':return [1]*(d+1)
    require(kind=='measure','bound type')
    return [math.comb(d,j) for j in range(d+1)]

def verify(row,data):
    kind,b,d,L=row['kind'],row['b'],row['d'],row['bits']
    require(b>0 and d>=1 and L>0,'witness parameters')
    R=powers(data,b,d,L)
    S=1<<L
    w=weights(d,kind)
    a=sum(w[1:])
    A=[]
    W=0
    for z in row['z']:
        q=int(z,16)
        v=[q]+[(-q*r+S//2)%S-S//2 for r in R[1:]]
        t=a*abs(q)+sum(c*abs(x) for c,x in zip(w[1:],v[1:]))
        A.append(v)
        W=max(W,t)
    require(len(A)==d+1 and rank(A)==d+1,'dependent rows')
    require(W>0,'degenerate witness')
    return S,W

def check(p,source):
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    doc=json.loads(p.read_text(encoding='ascii'))
    data=interval(source)
    print('rate interval from',source.name,'width',data[1]-data[0],
          'units of 10^-'+str(len(str(data[2]))-1))
    bounds={}
    for row in doc['proof']:
        kind,b,d=row['kind'],row['b'],row['d']
        key=(kind,b,d)
        require(key not in bounds,'duplicate witness')
        s,w=bounds[key]=verify(row,data)
        q=s//w
        print(kind,'power',b,'degree',d,'bits',row['bits'],
              'weight bound floor log2',q.bit_length()-1,'integer floor',q)
    for k in doc['orders']:
        floor=None
        for b,B,d in cases(k):
            s,w=bounds['measure',b,d]
            m=2*(B//b)
            h=math.isqrt((s**m)//((k+1)*w**m))
            floor=min(floor,h) if floor is not None else h
            print('case',k,b,B,d,'log2 lower',h.bit_length()-1)
        require(floor is not None and floor>0,'no useful bound')
        print('Recurrence order through',k,'height at least 2^'+str(floor.bit_length()-1),
              'integer lower',floor)
    print('Checked',len(bounds),'full-rank integer witnesses for all requested cases.')

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('certificate',type=Path)
    a.add_argument('--source',type=Path,required=True)
    args=a.parse_args()
    check(args.certificate,args.source)
