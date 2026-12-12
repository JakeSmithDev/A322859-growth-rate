"""Exact profile tables from equal-score group moments and two subset sums.

The only shared inputs with the explicit permutation search are the sequence
parameters. Outputs follow the same (translation, reflection, pattern)
ordering so the results of the two methods can be compared entrywise.
"""
from collections import Counter
from functools import lru_cache
from math import comb,factorial,prod
from pathlib import Path
import argparse
import sys
import time
import numpy as np
from cuda_driver import Cuda
from defects import hist_dtype,parts,examine,masks,name,digest,direct_check
from direct import canonical

def groups(k):
    return [(1,)*(k-sum(p))+p for p in parts(k)]

@lru_cache(None)
def assign(sizes,bins):
    if len(sizes)<len(bins):return 0
    if not sizes:return int(not bins)
    if sizes[0]==1:return factorial(len(sizes))
    a=sizes[0]
    total=0
    for i,b in enumerate(bins):
        if b>=a:
            rest=bins[:i]+bins[i+1:]+((b-a,) if b>a else ())
            total+=comb(b,a)*assign(sizes[1:],tuple(sorted(rest,reverse=True)))
    return total

def triangle(k,pats):
    order=sorted(range(len(pats)),key=lambda a:len(pats[a]))
    mat=np.zeros((len(pats),len(pats)),np.uint64)
    steps=[]
    bits=factorial(k).bit_length()
    for a in order:
        src=pats[a][::-1]
        d=prod(factorial(v) for v in Counter(src).values())
        sh=(d&-d).bit_length()-1
        if bits+sh>64:raise ArithmeticError('insufficient precision')
        steps.append((a,sh,pow(d>>sh,-1,1<<bits)))
        for j,p in enumerate(pats):
            val,rem=divmod(assign(src,p[::-1]),d)
            if rem or (len(p)>=len(src) and val!=int(a==j)):
                raise ArithmeticError(('diagonal check',a,j))
            if a!=j:mat[a,j]=val%(1<<bits)
    return mat,steps,(1<<bits)-1

def source(k,w,pats):
    code=Path(__file__).with_suffix('.cu').read_text(encoding='ascii')
    head=f'#define K {k}\n#define WID {w}\n#define NP {len(pats)}\n'
    terms=[]
    for j in range(1,k+1):
        expr='+'.join(f'{comb(i,j)}*counts[{i}]' for i in range(j,k+1))
        terms.append(f'    W s{j}={expr};')
    for i,p in enumerate(pats):
        expr='*'.join(f's{j}' for j in p)
        terms.append(f'    add_term(row+{i}ull*pitch,wt*{expr});')
    return head+code.replace('    // INSERT MOMENTS','\n'.join(terms))

def representatives(w,k):
    # Representatives of nonempty allowed sets, of every size up to k.
    arr=[np.zeros(1,np.uint32)]
    for lo in range(0,1<<(w-1),1<<20):
        x=2*np.arange(lo,min(1<<(w-1),lo+(1<<20)),dtype=np.uint32)+1
        x=x[np.bitwise_count(x)<=k]
        arr.append(x[x==canonical(x)])
    return np.concatenate(arr)

def invert(raw,mat,steps,mask):
    for j,shift,inv in steps:
        row=raw[j]
        if shift and np.any(row&((1<<shift)-1)):raise ArithmeticError('division not exact')
        row>>=shift
        row*=np.uint64(inv)
        for i in np.flatnonzero(mat[j]):
            row-=mat[j,i]*raw[i]
        row&=np.uint64(mask)

def streamed(c,w,k,functions,arr,words,table,mat,steps,mask):
    """Stage moment rows in host memory. Reduce the number of rows on the
    GPU before bit differences. Discard each input block after using it.
    Memory at width 30 is about 195 GB on the host and 15 GB on the GPU.
    """
    sums,lift,diff,take=functions
    n,m,r=len(arr),len(words),len(steps)
    span=len(table)
    b=min(r,8,1<<(31-w))
    blocks=[np.empty((min(b,r-j),n),np.uint64) for j in range(0,r,b)]
    start=last=time.perf_counter()
    chunk=min(n,1<<20)
    cap=1<<(29-k)
    with c.upload(arr) as req,c.buf(chunk*8*r) as val:
        for base in range(0,n,chunk):
            size=min(n-base,chunk)
            val.clear(size*8*r)
            for j in range(0,size,cap):
                z=min(cap,size-j)
                c.launch(sums,((z<<(k-1))+127)//128,128,[req.at(4*base),j,z,size,val])
                c.sync()
            tmp=val.get((r,size),np.uint64)
            for a,block in enumerate(blocks):
                block[:,base:base+size]=tmp[a*b:a*b+len(block)]
            del tmp
            now=time.perf_counter()
            if now-last>=45:
                print('sums',k,base+size-1,'of',n-1,'seconds',round(now-start,2),file=sys.stderr,flush=True)
                last=now
    print('sums pairs',(n-1)<<(k-1),'seconds',round(time.perf_counter()-start,3),flush=True)
    rows=[]
    with c.upload(words) as ws,c.upload(table) as rank,c.buf(b*8*span) as tmp,c.buf(b*8*m) as result:
        while blocks:
            d=len(blocks[0])
            with c.upload(blocks.pop(0)) as values:
                c.launch(lift,((span+255)//256,d),256,[rank,values,n,tmp,span])
                for pos in range(w-1):
                    c.launch(diff,((span+511)//512,d),256,[tmp,span,1<<pos])
                c.launch(take,((m+255)//256,d),256,[ws,m,tmp,span,result])
                rows.append(result.get((d,m),np.uint64))
            now=time.perf_counter()
            if now-last>=45:
                print('bit differences',k,min(len(rows)*b,r),'of',r,'seconds',round(now-start,2),file=sys.stderr,flush=True)
                last=now
    # Keep rows segmented, so no further copy of the full matrix is needed.
    print('recovered group moments',r,m,'seconds',round(time.perf_counter()-start,3),flush=True)
    out=np.empty((m,r),hist_dtype(k))
    for i in range(0,m,1<<15):
        t=min(i+(1<<15),m)
        batch=np.concatenate([u[:,i:t] for u in rows],axis=0)
        invert(batch,mat,steps,mask)
        if batch.max()>factorial(k):raise ArithmeticError('range')
        out[i:t]=batch.T
        now=time.perf_counter()
        if now-last>=45:
            print('inversion',k,t,'of',m,'seconds',round(now-start,2),file=sys.stderr,flush=True)
            last=now
    return out

def profiles(c,w,k,stream=False):
    t0=time.perf_counter()
    assert k>0 and w>=k and w<=30 and k<=15
    pats=groups(k)
    arr=representatives(w,k)
    words=arr[np.bitwise_count(arr)==k]
    assert np.array_equal(words,masks(w,k))
    n=len(arr)
    m=len(words)
    r=len(pats)
    span=1<<(w-1)
    table=np.zeros(span,np.uint32)
    table[arr[1:]>>1]=np.arange(1,n,dtype=np.uint32)
    mat,steps,mask=triangle(k,pats)
    print('classes k width sets orbits patterns',k,w,n-1,m,r,flush=True)
    names=['sums','lift','difference','gather_profiles']
    sums,lift,diff,take=c.load(source(k,w,pats),names)
    if stream or w>=28:
        v=streamed(c,w,k,(sums,lift,diff,take),arr,words,table,mat,steps,mask)
    else:
        b=min(8,r)
        with c.upload(arr) as req,c.buf(n*8*r) as val:
            val.clear()
            start=last=time.perf_counter()
            j=1
            # Do at most 2^28 summands in one kernel launch.
            cap=1<<(29-k)
            while j<n:
                z=min(cap,n-j)
                c.launch(sums,((z<<(k-1))+127)//128,128,[req,j,z,n,val])
                c.sync()
                j+=z
                now=time.perf_counter()
                if now-last>=45:
                    print('sums',k,j-1,'of',n-1,'seconds',round(now-start,2),file=sys.stderr,flush=True)
                    last=now
            end=time.perf_counter()
            print('sums pairs',(n-1)<<(k-1),'seconds',round(end-start,3),flush=True)
            with c.upload(words) as ws,c.upload(table) as rank,c.buf(b*8*span) as tmp,c.buf(r*8*m) as result:
                for start in range(0,r,b):
                    d=min(b,r-start)
                    c.launch(lift,((span+255)//256,d),256,[rank,val.at(start*8*n),n,tmp,span])
                    for pos in range(w-1):
                        c.launch(diff,((span+511)//512,d),256,[tmp,span,1<<pos])
                    c.launch(take,((m+255)//256,d),256,[ws,m,tmp,span,result.at(start*8*m)])
                raw=result.get((r,m),np.uint64)
        invert(raw,mat,steps,mask)
        if raw.max()>factorial(k):raise ArithmeticError('range')
        v=np.ascontiguousarray(raw.T,dtype=hist_dtype(k))
    examine(v,k,m)
    if k<=9:
        for j in sorted(set((0,m//3,m-1))):direct_check(words[j],v[j],k)
    print('profile',k,w,m,r,digest(v),'seconds',round(time.perf_counter()-t0,3),flush=True)
    return v

def finish(o,w,k,values):
    path=o.out/name(w,k)
    pieces=o.split if k==o.last else 1
    # Existing outputs are checked byte for byte, never overwritten.
    work=[]
    for j in range(pieces):
        q=path if pieces==1 else path.with_suffix(f'.part{j}of{pieces}.npy')
        a=values[j::pieces]
        if q.exists():
            prev=np.load(q,allow_pickle=False,mmap_mode='r')
            if prev.dtype!=a.dtype or not np.array_equal(prev,a):
                raise ArithmeticError(('profile mismatch',q))
            print('matched',k,j,len(a),digest(np.ascontiguousarray(a)),flush=True)
        elif j in o.reserve and pieces>1:
            print('reserved',k,j,len(a),digest(np.ascontiguousarray(a)),flush=True)
        elif o.check:
            raise FileNotFoundError(q)
        else:
            work.append((q,j,a))
    for q,j,a in work:
        b=np.ascontiguousarray(a)
        with q.open('xb') as f:np.save(f,b,allow_pickle=False)
        print('created',k,j,len(a),digest(b),flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--device',type=int,default=0)
    p.add_argument('--end',type=int,default=26)
    p.add_argument('--first',type=int,default=1)
    p.add_argument('--last',type=int,default=13)
    p.add_argument('--split',type=int,default=1,help='write or check this many pieces at last k')
    p.add_argument('--reserve',type=int,nargs='*',default=[],help='compare if present, skip creating these pieces')
    p.add_argument('--stream',action='store_true',help='stage blocks in RAM, automatic from width 28')
    p.add_argument('--check',action='store_true')
    o=p.parse_args()
    assert o.split>=1 and 1<=o.first<=o.last<=15 and 2<=o.end<=30 and 2*o.last-1<=o.end
    o.out.mkdir(parents=True,exist_ok=True)
    with Cuda(o.device) as c:
        for k in range(o.first,o.last+1):
            w=min(2*k+1,o.end)
            result=profiles(c,w,k,o.stream)
            finish(o,w,k,result)
            del result

if __name__=='__main__':main()
