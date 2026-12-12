"""Check and invert complete sets of separator.py logs. Standard library only.

Each width panel has one quadruple per nonempty cardinality t, in order.
Fields: mask count, sum Q_K, sum Q_{K-1} (unused at width 2K), sum Q_i Q_j.
Here i,j are the actual class sizes of the board, with i+j = width.
"""
from collections import Counter
from functools import lru_cache
from math import comb,factorial
from pathlib import Path
import argparse,re

def check(test,*info):
    if not test:raise ArithmeticError(info)

def reverse(m,k):
    return int(format(m,'0'+str(k-1)+'b')[::-1],2)

def middles(k):
    return [m for m in range(1<<(k-1)) if m<=reverse(m,k)]

@lru_cache(None)
def expected(k,n,bits,length):
    a=(k+1)//2
    # Both endpoints of [2k] held. All other external bits are free.
    v=[0]*(n+1)
    if n==2*k:
        for j in range(2*a-1):v[2+bits+j]+=comb(2*a-2,j)
    # Bottom endpoint held, top absent. For a translation by n-h, all
    # selected positions must be < h before translation.
    for h in range(a+length if length else 1,n+1):
        free=min(a,h)-1+max(0,min(2*k-1,h)-(a+k-1))
        for j in range(free+1):v[1+bits+j]+=comb(free,j)
    return v

def sizes(ms,k):
    profiles=Counter()
    for m in ms:
        profiles[m.bit_count(),m.bit_length()]+=1
        mr=reverse(m,k)
        if m!=mr:profiles[mr.bit_count(),mr.bit_length()]+=1
    counts={}
    for n in (2*k,2*k-1,2*k-2):
        v=[0]*(n+1)
        for (j,d),freq in profiles.items():
            for t,z in enumerate(expected(k,n,j,d)):v[t]+=z*freq
        counts[n]=v
    return counts

def read(paths):
    k=chunk=None
    panels={}
    complete=set()
    matches=0
    seen=set()
    qcount=0
    for path in paths:
        data=[s.split() for s in path.read_text(encoding='ascii').splitlines() if s.strip()]
        first=data[0]
        check(len(first)==10 and first[0::2]==['separator','chunk','mod','offset','device'],path)
        kk,cc,mod,offset,device=map(int,first[1::2])
        if k is None:
            k,chunk=kk,cc
            check(3<=k<=19 and k%2==1 and chunk>=1,path,'parameters')
            reps=middles(k)
            check(len(reps)==((1<<(k-1))+(1<<((k-1)//2)))//2,k)
            panels={n:[[0]*(n+1) for j in range(4)] for n in (2*k,2*k-1,2*k-2)}
        check(kk==k and cc==chunk and 0<=offset<mod and device>=0,path,'header')
        check(data[-1][:3]==['done',str(k),'seconds'] and len(data)%5==2,path,'incomplete')
        for pos in range(1,len(data)-1,5):
            row=data[pos]
            check(len(row)==7 and row[0]=='block',path,pos)
            idx,count,lo,hi,match=map(int,row[1:6])
            check(idx>=0 and idx%mod==offset and idx not in complete,path,idx,'duplicate or misplaced block')
            h=row[6]
            check(re.fullmatch('[0-9a-f]{64}',h) and h not in seen,path,idx,'digest')
            seen.add(h)
            ms=reps[idx*chunk:(idx+1)*chunk]
            check(ms and (len(ms),ms[0],ms[-1])==(count,lo,hi),path,idx,'range')
            actual=sum(5 if m!=reverse(m,k) else 3 for m in ms)*(1<<(k-1))
            check(0<=match<=actual,path,idx,'sample size')
            qcount+=actual
            complete.add(idx)
            matches+=match
            masks=sizes(ms,k)
            for i,(n,values) in enumerate(panels.items()):
                line=data[pos+1+i]
                check(line[:2]==['width',str(n)] and len(line)==4*n+2,path,idx,n)
                for t in range(1,n+1):
                    fields=list(map(int,line[4*t-2:4*t+2]))
                    s,x,y,z=fields
                    check(s==masks[n][t],path,idx,n,t,'translations')
                    check(s*t<=x<=s*t**k and s*t**2<=z<=s*t**n,path,idx,n,t,'range')
                    if n==2*k:
                        check(y==0 and s*z>=x*x,path,idx,n,t,'K square')
                    else:
                        check(s*t<=y<=s*t**(k-1) and max(0,t-k+1)*y<=x<=t*y,path,idx,n,t,'extension')
                        if n==2*k-2:check(s*z>=y*y,path,idx,n,t,'smaller square')
                    for v,q in zip(values,fields):v[t]+=q
            check(data[pos+4][:3]==['end',str(idx),'seconds'],path,idx,'end')
    check(complete==set(range((len(reps)+chunk-1)//chunk)),k,'incomplete blocks')
    print('K',k,'representatives',len(reps),'blocks',len(complete),'entries',qcount,'reference matches',matches)
    return k,panels

def pairs(r,d):
    a,b=divmod(r,d)
    return (a+2)**b*(a+1)**(d-b)

def invert(n,v,parts):
    r=sum(parts)
    two=sum((n-d)*product(pairs(j,d) for j in parts) for d in range(1,n))
    check(v[0]==0 and v[1]==n and v[2]==two,n,r,'one and two labels')
    result=[]
    for t,val in enumerate(v):
        z=val-sum(comb(n-j,t-j)*u for j,u in enumerate(result))
        cap=comb(n,t)*sum((-1)**(t-i)*comb(t,i)*i**r for i in range(t+1))
        check(0<=z<=cap,n,r,t,'image count')
        if t<=r and t>0:check(z>0,n,r,t,'decreasing run')
        if t>r:check(z==0,n,r,t,'excess image size')
        result.append(z)
    check(sum(result)==v[-1],n,r,'total')
    check(result[-1]==sum((-1)**(n-t)*z for t,z in enumerate(v)),n,'alternating')
    return result

def product(a):
    v=1
    for x in a:v*=x
    return v

def main(paths,ref,details):
    k,panels=read(paths)
    table={int(n):int(a) for n,a in (s.split() for s in ref.read_text(encoding='ascii').splitlines())} if ref else {}
    for n,(s,x,y,h) in panels.items():
        check(s[1:]==[comb(n,t) for t in range(1,n+1)],n,'binomial')
        xx=invert(n,x,[k])
        yy=invert(n,y,[k-1]) if n<2*k else None
        zz=invert(n,h,[(n+1)//2,n//2])
        check(zz[n]<=factorial(n),n,'factorial')
        if n in table:check(zz[n]==table[n],n,zz[n],table[n])
        if details:
            print('n t masks sumQK sumQL sumProduct imageK imageL imageProduct')
            for t in range(1,n+1):
                print(n,t,s[t],x[t],y[t] if yy else '-',h[t],xx[t],yy[t] if yy else '-',zz[t])
        print('n',n,'nonempty',sum(s),'injective K',xx[k],'L',yy[k-1] if yy else '-')
        print('a',n,zz[n])
    print('All coverage and image checks passed.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('paths',type=Path,nargs='+')
    p.add_argument('--counts',type=Path)
    p.add_argument('--details',action='store_true')
    o=p.parse_args()
    main(o.paths,o.counts,o.details)
