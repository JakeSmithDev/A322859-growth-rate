"""Compare the independent coefficient logs with exact integer counts.
An optional --buffers directory additionally needs NumPy. It hashes the
raw intermediate arrays after the .npy header, with no GPU or C library.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from math import comb,factorial
from pathlib import Path
import re
DATA=Path(__file__).resolve().parents[1]/'data'

def read(name):
    return [s.split() for s in (DATA/(name+'.txt')).read_text(encoding='ascii').splitlines() if s.strip()]

def reps(w,k):
    # Alternative: fix cardinality and span before counting fixed points.
    m=1
    for t in range(2,k+1):
        for d in range(t-1,w):
            if (t%2==0 or d%2==0):
                m+=comb((d-1)//2,(t-2)//2)
    total=m+sum(comb(w-1,t) for t in range(k))
    if total%2:raise ArithmeticError('fixed point count')
    return total//2

@lru_cache(None)
def cumulative(bits,cap):
    return sum(comb(bits,j) for j in range(cap+1))

def part_size(index,k,w,block):
    """Count canonical representatives in one high-bit block without
    generating any allowed sets. For a nonzero high prefix, compare it
    to the corresponding reversed low bits until the first difference.
    """
    if not index:return reps(min(block+1,w),k)
    b=index.bit_length()
    n=block+1-b
    if n<0 or b+block+1>w:raise ArithmeticError('bad prefix size')
    cap=k-1-index.bit_count()
    ans=0
    for pos in range(b-2,-1,-1):
        if (index>>pos)&1:cap-=1
        else:ans+=cumulative(n+pos,cap-1)
    pal=sum(cumulative(n//2,(cap-j)//2) for j in range(1+n%2))
    return ans+(cumulative(n,cap)+pal)//2

def run(last,work):
    table={int(n):int(x) for n,x in read('counts')}
    sources={(2,1):'subset-sums',(3,2):'subset-32',(1,1):'subset-11'}
    for (u,v),name in sources.items():
        a=read(name)
        if a[0]!=['u','v',str(u),str(v)] or a[-1][-1]!='passed.':raise ArithmeticError(name)
        seq=[int(y) for j,y in a[1:-1]]
        if (u,v)==(2,1):ref=table
        elif (u,v)==(1,1):
            ref={0:1,1:1,2:1,3:3}
            for r in read('minima')[1:]:
                if r[1]=='larger' and int(r[6])==(1<<int(r[2]))-1:
                    ref[int(r[2])]=int(r[4])
        else:ref={int(r[2]):int(r[3]) for r in read('slope-counts') if r[:2]==[str(u),str(v)]}
        if seq!=[ref[n] for n in range(len(seq))]:raise ArithmeticError(('slope',name))
        print('Polynomial-space check',u,v,'through',len(seq)-1)
    if read('coefficient-test')[-1]!=['All','tested','slot','sums','agree.']:
        raise ArithmeticError('slot test')
    def verify(arr,digest,shape):
        if not re.fullmatch('[a-f0-9]{64}',digest):raise ArithmeticError(digest)
        if work is not None:
            import numpy as np
            v=np.load(work/arr,allow_pickle=False,mmap_mode='r')
            if v.dtype!=np.uint64 or v.shape!=shape:raise ArithmeticError(('type',arr))
            d=sha256(memoryview(v).cast('B')).hexdigest() if v.size else sha256(b'').hexdigest()
            if d!=digest:raise ArithmeticError(arr)
    records=defaultdict(dict)
    width=min(36,2*last+1)
    names=['coefficient-pre']
    if last>=16:names+=['coefficient-device0','coefficient-device1']
    for name in names:
        for r in read(name):
            if r[0]=='K':
                k,w,low,block,n,count=map(int,(r[1],r[3],r[5],r[7],r[9],r[12]))
                assert n==reps(w,k) and count==n*2**(k-1)
                assert block==25 and w==min(36,2*k+1) and low==min(16,k)
            if r[0] in ('read','wrote'):
                i,z,a,b,n=map(int,r[1:6])
                if z>width:continue
                assert b==k and a==max(low,z//2)
                assert z==(min((i+1)<<block,1<<(w-1))-1).bit_length()+1
                if n!=part_size(i,k,w,block):
                    raise ArithmeticError(('prefix count',k,i,n))
                if k==18:assert i.bit_count()%2==int(name[-1])
                if i in records[k]:raise ArithmeticError('duplicate batch')
                records[k][i]=n
                verify(f'Q{k:02}w{w:02}l{low:02}b{block:02}-{i:05}.npy',r[6],(k+1-a,n))
    pairs=0
    for k in [*range(1,16),*([18] if last>=16 else [])]:
        w=min(width,2*k+1)
        batch=records[k]
        n=reps(w,k)
        if sorted(batch)!=list(range(1<<max(0,w-26))) or sum(batch.values())!=n:
            raise ArithmeticError(('mask count',k))
        pairs+=n<<(k-1)
        print('Coefficient batch',k,'through width',w,'masks',n,'parts',len(batch))
    print('Slot summands',pairs)
    covered={}
    logs={}
    comp={}
    for end in range(14,last+1):
        for r in read('coefficient-check'+str(end)):
            if r[0]=='a':
                n,z=map(int,r[1:])
                assert n not in covered and z==table[n]
                covered[n]=z
            elif r[0]=='table':
                k,w,n,mi,ma=map(int,r[1:6])
                assert 0<mi<=ma<=factorial(k) and w==min(36,2*k+1) and n==comb(w-1,k-1)
                assert k not in logs
                logs[k]=r
                verify(f'F{k:02}w{w:02}.npy',r[6],(n,))
            elif r[:4]==['all','anchored','entries','matched']:
                k,n=map(int,r[-2:])
                assert n==int(logs[k][3]) and k not in comp
                comp[k]=n
    assert sorted(comp)==list(range(4,last+1))
    assert sorted(covered)==list(range(2*last+1))
    assert sorted(logs)==list(range(1,last+1))
    for r in read('coefficient-split'):
        if r[0]=='table':
            k=int(r[1])
            assert logs[k]==r
            verify(f'F{k:02}w{int(r[2]):02}split.npy',r[6],(int(r[3]),))
    print('Split and unsplit tables have matching hashes at k=13 and k=14.')
    print('Matching anchored counts for k=4..'+str(last),sum(comp.values()))
    print('All a(n) match for n=0..'+str(2*last)+'.')
    if work is not None:print('All requested array shapes and payload hashes agree.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--last',type=int,default=18,choices=range(15,19))
    p.add_argument('--buffers',type=Path)
    o=p.parse_args()
    run(o.last,o.buffers)
if __name__=='__main__':main()
