"""Score-multiplicity histograms for the parity blocks, k <= 13.

For each k use one representative per translation and reflection orbit.
The hash is injective on every partition of k. It is checked before use.
All counters, canonicalizations and checks are integer operations.
"""
import argparse,hashlib,itertools,math,sys,time
from pathlib import Path
import numpy as np
from cuda_driver import Cuda
from direct import canonical,sets

weights=[0,0,1,7,29,67,77,108,54,18,34,26,13,24]

def hist_dtype(k):
    return np.uint64 if k>=13 else np.uint32

def parts(n,m=2):
    yield ()
    for i in range(m,n+1):
        for p in parts(n-i,i):
            yield (i,)+p

def hist_info(k):
    patterns=list(parts(k))
    codes=np.array([sum(weights[u] for u in p) for p in patterns],np.uint32)
    assert len(set(codes))==len(patterns)
    return patterns,codes

def masks(width,k):
    v=np.concatenate([u for u in sets(width,k,True)])
    return v[canonical(v)==v]

def name(w,k):
    return f'profiles{w:02}-{k:02}.npy'

def digest(arr):
    return hashlib.sha256(memoryview(arr).cast('B')).hexdigest()

def examine(arr,k,count):
    pats,codes=hist_info(k)
    assert arr.shape==(count,len(pats)) and arr.dtype==hist_dtype(k)
    assert arr[:,0].min()>=1 and (arr.sum(axis=1,dtype=np.uint64)==math.factorial(k)).all()

def direct_check(m,r,k):
    d={p:0 for p in parts(k)}
    x=[i for i in range(32) if int(m)&(1<<i)]
    for perm in itertools.permutations(x):
        seen={}
        for j,v in enumerate(perm):
            seen[v-j]=seen.get(v-j,0)+1
        d[tuple(sorted(v for v in seen.values() if v>1))]+=1
    assert list(r)==list(d.values())

def half(c,w,k,o):
    a=masks(w,k)
    if o.mod>1:
        a=a[o.offset::o.mod].copy()
    pats,codes=hist_info(k)
    bins=int(codes.max())+1
    steps=np.zeros(16,np.int32)
    steps[:13]=np.diff(weights)
    path=o.out/name(w,k)
    if o.mod>1:path=path.with_suffix(f'.part{o.offset}of{o.mod}.npy')
    if not o.test and path.exists():
        val=np.load(path,mmap_mode='r')
        examine(val,k,len(a))
        print('existing',k,w,len(a),len(pats),digest(val),flush=True)
        return
    if o.test:a=a[:o.test]
    r=min(k,o.tail)
    N=math.prod(range(r+1,k+1))
    macros=dict(K=k,R=r,DUP=o.dup,BINS=bins)
    source=''.join(f'#define {key} {u}\n' for key,u in macros.items())
    func,=c.load(source+Path(__file__).with_suffix('.cu').read_text(encoding='ascii'),['defects'])
    gy=min(o.groups,(N+127)//128)
    head=math.factorial(k)
    assert N<=2**31-1 and 1<=gy<=65535
    assert 128*((N+gy*128-1)//(gy*128))*math.factorial(r)<2**32
    dtype=hist_dtype(k)
    item=np.dtype(dtype).itemsize
    assert head<2**(8*item)
    arr=np.zeros((len(a),len(codes)),dtype)
    done=0
    size=min(max(1,10**10//head),65536)
    cap=min(65536,len(a))
    t0=last=time.perf_counter()
    with c.upload(a) as jobs,c.upload(steps) as step,c.buf(cap*bins*item) as out:
        while done<len(a):
            z=min(size,cap,len(a)-done)
            start=time.perf_counter()
            out.clear(item*z*bins)
            c.launch(func,(z,gy),128,[jobs.at(4*done),out,step,N])
            raw=out.get((z,bins),dtype)
            arr[done:done+z]=raw[:,codes]
            done+=z
            t=time.perf_counter()
            size=min(2*size,max(1,int(z*.16/max(.0001,t-start))))
            if t-last>45:
                print('k',k,'masks',done,'of',len(a),'seconds',round(t-t0,2),
                      'Gorders/sec',round(1e-9*done*head/(t-t0),3),file=sys.stderr,flush=True)
                last=t
    elapsed=time.perf_counter()-t0
    examine(arr,k,len(a))
    if k<=9:
        for j in sorted(set([0,len(a)//3,len(a)-1])):
            direct_check(a[j],arr[j],k)
    if not o.test:
        np.save(path,arr,allow_pickle=False)
    print('test' if o.test else 'saved',k,w,len(a),len(pats),digest(arr),
          'seconds',round(elapsed,3),'Gorders/sec',round(1e-9*len(a)*head/elapsed,3),flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--device',type=int,default=0)
    p.add_argument('--end',type=int,default=26)
    p.add_argument('--first',type=int,default=1)
    p.add_argument('--last',type=int,default=13)
    p.add_argument('--mod',type=int,default=1)
    p.add_argument('--offset',type=int,default=0)
    p.add_argument('--tail',type=int,default=5,choices=range(2,10))
    p.add_argument('--dup',type=int,default=8,choices=(1,2,4,8,16,32))
    p.add_argument('--groups',type=int,default=128)
    p.add_argument('--test',type=int,default=0)
    o=p.parse_args()
    assert 0<=o.offset<o.mod and 1<=o.first<=o.last<=13 and 2<=o.end<=26
    o.out.mkdir(exist_ok=True,parents=True)
    with Cuda(o.device) as c:
        for k in range(o.first,o.last+1):
            if 2*k-1<=o.end:
                half(c,min(2*k+1,o.end),k,o)

if __name__=='__main__':main()
