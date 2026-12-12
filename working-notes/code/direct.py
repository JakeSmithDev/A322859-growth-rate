"""Independent row-first search, using reflection and translation. CUDA, k<=12.
Example: python code/direct.py 24 --device 0
Outputs decimal integers. A second algorithm is in meet.py.
"""
import argparse
import math
from pathlib import Path
import time
import sys
import numpy as np
from cuda_driver import Cuda

def canonical(m):
    # Right-justify both the original mask and its reflection.
    m=np.maximum(m,np.uint32(1))
    x=m.copy()
    for q,w in [(1,0x55555555),(2,0x33333333),(4,0x0f0f0f0f),
                (8,0x00ff00ff),(16,0x0000ffff)]:
        x=((x&np.uint32(w))<<q)|((x>>q)&np.uint32(w))
    return np.minimum(m//(m&(-m)),x//(x&(-x)))

def sets(n,k,odd=False):
    for start in range(1 if odd else 0,1<<n,1<<20):
        v=np.arange(start,min(start+(1<<20),1<<n),2 if odd else 1,dtype=np.uint32)
        yield v[np.bitwise_count(v)==k]

def half(c,N,k,tail,limit=None):
    width=min(N,2*k+1)
    jobs=[]
    for v in sets(width,k,True):
        jobs.append(v[canonical(v)==v])
    js=np.concatenate(jobs)
    if limit:
        js=js[:limit]
    tail=min(tail,max(k-1,1))
    nb=math.prod(range(tail+1,k+1))
    source=(f"#define K {k}\n#define R {tail}\n"+
            Path(__file__).with_name('direct.cu').read_text(encoding='ascii'))
    direct,=c.load(source,['direct'])
    gridy=(nb+127)//128
    with c.upload(js) as dev,c.buf(4<<width) as out:
        out.clear()
        start=time.perf_counter()
        i=0
        chunk=max(1,min(65536,int(3e10/math.factorial(k))))
        last=start
        while i<len(js):
            k1=min(len(js)-i,chunk)
            t=time.perf_counter()
            c.launch(direct,(k1,gridy),128,[dev.at(4*i),out])
            c.sync()
            i+=k1
            now=time.perf_counter()
            elapsed=max(now-t,0.0001)
            chunk=max(1,min(2*chunk,max(1,int(k1*0.080/elapsed))))
            if now-last>=45:
                print('progress',k,i,len(js),round(now-start,1),file=sys.stderr,flush=True)
                last=now
        val=out.get(1<<width)
    print(f'k={k} prefix={nb} masks={len(js)} seconds={time.perf_counter()-start:.3f}',
          file=sys.stderr,flush=True)
    if not limit and (val[js].min()==0 or int(val.max())>math.factorial(k)):
        raise AssertionError("ordering count out of range")
    return val

def total(n,k,new,old):
    v=0
    for s in sets(n,k):
        a=new[canonical(s)].astype(np.uint64)
        b=old[canonical(((1<<n)-1)^s)].astype(np.uint64)
        # 12!^2 fits in uint64, the sum is an unbounded Python integer.
        v+=sum(map(int,a*b))
    return v

def main():
    p=argparse.ArgumentParser()
    p.add_argument('N',type=int)
    p.add_argument('--device',type=int,default=0)
    p.add_argument('--tail',type=int,default=7)
    p.add_argument('--benchmark',type=int)
    args=p.parse_args()
    if not 2<=args.N<=24 or not 5<=args.tail<=9:
        p.error('requires 2<=N<=24 and 5<=tail<=9')
    with Cuda(args.device) as c:
        if args.benchmark:
            x=half(c,args.N,(args.N+1)//2,args.tail,args.benchmark)
            print("partial sum",int(x.sum()))
            return
        print(0,1)
        print(1,1)
        last=None
        for k in range(1,(args.N+1)//2+1):
            val=half(c,args.N,k,args.tail)
            for n in range(max(2,2*k-1),min(args.N,2*k)+1):
                print(n,total(n,k,val,last if n%2 else val),flush=True)
            last=val

if __name__=="__main__": main()
