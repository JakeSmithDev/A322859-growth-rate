"""Integer test of the sixth-order term in other directions.

The direct route loops over row assignments by incidence alone.
The longer test uses spans and sums of affine products. No floating point.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm
from collections import Counter
from period_test import phases,least
from eighth_uniform import names
from certify import require

# The first, second and third partitions are rows, columns and scores.
PARTITIONS=[
 ('135.46.0.2','034.25.16','23.14.056'),
 ('01.35.2.4.6','034.25.16','23.14.056'),
 ('23.014.5.6.7','24.35.06.17','34.25.16.07'),
 ('01.24.36.5.7','34.05.26.17','23.145.067'),
 ('01.24.36.5.7','23.145.067','34.05.26.17')]

def assignments(n,parts):
    def index(groups):
        return {e:k for k,s in enumerate(groups.split('.')) for e in s}
    r=index(parts[0])
    c=index(parts[1])
    rel=[]
    for s in parts[2].split('.'):
        for z in s[1:]:
            rel.append((c[s[0]],c[z],r[s[0]],r[z]))
    nr=max(r.values())+1
    nc=max(c.values())+1
    # Offsets in row units, computed separately for each component.
    adj=[[] for i in range(nc)]
    for u,v,i,j in rel:
        adj[u].append((v,i,j))
        adj[v].append((u,j,i))
    todo=set(range(nc))
    order=[]

    components=[]
    while todo:
        u=min(todo)

        todo.remove(u)
        seen=[u]
        for x in seen:
            for y,i,j in adj[x]:
                if y in todo:
                    order.append((x,y,i,j))
                    seen.append(y)
                    todo.remove(y)
        components.append(seen)
    out=Counter()
    y=[0]*nc
    for x in product(range(n),repeat=nr):
        for i,j,a,b in order:
            y[j]=y[i]+x[b]-x[a]
        for i,j,a,b in rel:
            if y[j]!=y[i]+x[b]-x[a]:break
        else:
            spans=tuple(max(y[k] for k in group)-min(y[k] for k in group) for group in components)
            out[gcd(*y),spans,x[-3]==x[-1],x[-3]==x[-2]]+=1
    return out

def direct(tables,n,A,B):
    def entries(t,which=-1):
        s=0
        for (d,spans,eq1,eq2),m in t.items():
            if d%B or (which==1 and not eq1) or (which==2 and not eq2):continue
            for z in spans:m*=max(0,n-A*(z//B))
            s+=m
        return s
    a,b,g,x,y=tables
    return (entries(a),entries(b),entries(b,1),entries(b,2),
            entries(g),entries(g,2),entries(x),entries(y))

def pair(lo,hi,r,b,c,a):
    # sum from lo to hi of (r-b*i)(c-a*i).
    if hi<lo:return 0
    m=hi-lo+1
    return (m*r*c-(r*a+b*c)*((lo+hi)*m//2)
            +b*a*((hi*(hi+1)*(2*hi+1)-(lo-1)*lo*(2*lo-1))//6))

def rapid(n,a,b):
    x=c=y=z=g=k=d=e=0
    nx=(n-1)//a
    nr=(n-1)//b
    for s in range(min(nr//4,nx//2)+1):
        sign=1 if s==0 else 2
        h=n-4*b*s
        l=n-2*a*s
        x+=sign*h*l
        y+=sign*h*l
        z+=sign*h*max(0,n-3*a*s)
        k+=sign*h*(n-a*s)*l
        e+=sign*h*(n-b*s)*l
        d+=sign*((s+1)*h*l+2*pair(s+1,min(2*s,nx-s),h,0,n-a*s,a)
                +2*pair(2*s+1,min(nr-2*s,nx-s),n-2*b*s,b,n-a*s,a))
    for u in range(min(nr//2,nx)+1):
        w=1 if u==0 else 2
        r=n-2*b*u
        t=n-a*u
        limit=min(nr//2,nr-2*u,nx)
        c+=w*r*t
        g+=w*r*t*n
        for lo,hi,r0,b0,cm,am in [(1,min(u,limit),r,b,t,0),
                                   (u+1,min(2*u,limit),r,b,n,a),
                                   (2*u+1,limit,n,2*b,n,a)]:
            if lo>hi:continue
            c+=w*(pair(lo,hi,r0,b0,cm,am)+pair(lo,min(hi,nx-u),r0,b0,t,a))
            g+=2*w*t*pair(lo,hi,r0,b0,n,a)
    return x,c,y,z,g,k,d,e

def interpolation(nodes):
    base=[]
    for a in nodes:
        p=[1]
        divisor=1
        for b in nodes:
            if b!=a:
                p=[x-b*y for x,y in zip([0]+p,p+[0])]
                divisor*=a-b
        base.append((p,divisor))
    d=lcm(*(y for x,y in base))
    return [[x*(d//q) for x,q in ((p[k],e) for p,e in base)] for k in range(6)],d

def amplitudes(a,b):
    if a>=2*b:return F(0),F(0)
    t=F(a,4*b)
    width=1-2*t
    c=max(F(0),1-3*t)
    G=width*(1-t)
    D1=(G-c*c)/a
    D2=3*width/4
    V=width+c-G/2
    U=4*width+2*V-D1-D2
    return U,V

def main():
    cases=[(1,1),(2,1),(3,1),(3,2),(4,3),(5,2),(5,3),(5,4),(7,3),(10,3)]
    small=held=tested=0
    direct_tables={n:[assignments(n,p) for p in PARTITIONS] for n in range(1,13)}
    summaries=[]
    for u,v in cases:
        require(gcd(u,v)==1,'primitive')
        d=u*v
        L=12*d
        allwaves=[F(0)]*L
        added=set()
        for a,b in [(v,u),(u,v)]:
            U,V=amplitudes(a,b)
            print('orientation',a,b,'period',L,'uniform U V',U,V)
            print('n',*names)
            raw={}
            for n in range(1,8*L+1):
                row=rapid(n,a,b)
                raw[n]=row
                if n in direct_tables:
                    alt=direct(direct_tables[n],n,a,b)
                    if row!=alt:raise ArithmeticError(('direct',n,a,b,row,alt))
                    small+=len(row)
                print(n,*row)
            print('residue | required powers',*names,'combined')
            result={}
            waves={}
            for j in range(1,L+1):
                nodes=[j+k*L for k in range(6)]
                basis,D=interpolation(nodes)
                vals=[]
                for i in range(8):
                    coeff=[sum(raw[n][i]*z for n,z in zip(nodes,h)) for h in basis]
                    for k in (6,7):
                        n=j+k*L
                        if sum(x*n**m for m,x in enumerate(coeff))!=raw[n][i]*D:
                            raise ArithmeticError(('holdout',n,a,b,i))
                        held+=1
                    vals.append(F(coeff[1 if i<4 else 2],D))
                B,C,C1,C2,G,Gid,D1,D2=vals
                z=-8*B+4*C-4*C1-4*C2-G+2*Gid+2*D1+2*D2
                print(j%L,*vals,z)
                result[j%L]=z
                w=sum((U,V,-U,-V)[len(range(r,j,b))%4] for r in range(b))
                waves[j%L]=w
                allwaves[j%L]+=w
            print('residue projection prediction')
            for j in range(L):
                i=(j+6*d)%L
                left=(result[j]-result[i])/2
                right=(waves[j]-waves[i])/2
                print(j,left,right)
                if left!=right:raise ArithmeticError(('projection',j,a,b,left,right))
                tested+=1
            if a<2*b:
                added.update(F(j,4*b) for j in range(4*b) if j*6*d%(4*b))
        p=least(allwaves)
        required=6*d if v%2==0 and u>=2*v else 12*d
        require(lcm(p,6*d)==required,'period rule')
        size=2*u*(v%2)+2*v*(u%2)*(u<2*v)-2*(u%2)*(v%2)*(u<2*v)
        require(size==len(added),'frequency count')
        summaries.append((u,v,p,required,phases(u,v),size,phases(u,v)+size))
    print('u v period_T4 combined_period bound_through_five new bound_through_six')
    for line in summaries:print(*line)
    print('Direct entries',small,'held-out entries',held,'projections',tested,'all matched.')

if __name__=='__main__':main()
