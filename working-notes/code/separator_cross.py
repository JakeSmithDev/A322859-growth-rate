"""Compare every common low word from the score cut and slot inclusion-exclusion.

Counts, ordering and checksums can also be audited from the archived logs
without the large buffers, by omitting the directory arguments. The live
comparison needs NumPy and the shared library built from separator_sum.c.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
from coefficient_check import reps,part_size
from separator_read import check,reverse,middles

def logs(paths):
    for path in paths:
        for s in path.read_text(encoding='ascii').splitlines():
            if s.strip():yield s.split()

def overlap_logs(o):
    k=o.k
    a=middles(k)
    index={}
    for row in logs(o.logs):
        if row[0]=='separator':
            check(int(row[1])==k,'separator size')
            chunk=int(row[3])
        if row[0]=='block':
            idx,count,lo,hi=map(int,row[1:5])
            ms=a[idx*chunk:(idx+1)*chunk]
            check((len(ms),ms[0],ms[-1])==(count,lo,hi),'middle range')
        if row[0]=='end':
            check(len(row)==7 and row[4]=='overlap' and int(row[1])==idx and idx not in index,'block end')
            n=int(row[5])
            check(0<=n<=len(ms)*(1<<(k-1)) and re.fullmatch('[0-9a-f]{64}',row[6]),'block size')
            index[idx]=(ms,n,row[6])
    check(sum(len(x[0]) for x in index.values())==len(a),'middle coverage')
    check([m for i in sorted(index) for m in index[i][0]]==a,'ordered ranges')
    return index

def coefficients(o):
    k=o.k-1
    w=2*k
    index={}
    for row in logs(o.source):
        if row[0]=='K':
            check([int(row[i]) for i in (1,3,5,7)]==[k,w,o.bottom,o.block],'coefficient parameters')
        if row[0] in ('wrote','read'):
            i,z,low,top,n=map(int,row[1:6])
            check(top==k and low==max(o.bottom,z//2) and i not in index,'coefficient index')
            check(n==part_size(i,k,w,o.block) and re.fullmatch('[0-9a-f]{64}',row[6]),'coefficient length')
            index[i]=(n,k-low+1,row[6])
    check(sorted(index)==list(range(1<<(w-1-o.block))),'coefficient coverage')
    return index

def compare(o,ix,parts,total):
    import ctypes as ct
    import numpy as np
    k=o.k
    a=(k+1)//2
    high=1<<(a-2)
    rows=1<<(o.block-(a-1))
    length=np.zeros((1<<(k-1),high),dtype='<u2')
    offset=np.zeros(length.shape,dtype='<u8')
    seen=bytearray(1<<(k-1))
    values=np.empty(total,dtype='<u8')
    p=0
    for i in sorted(ix):
        ms,n,h=ix[i]
        name=o.overlap/f'smaller-{k:02}-{i:06}.bin'
        data=name.read_bytes()
        check(sha256(data).hexdigest()==h,'sidecar hash',i)
        start=p
        off=0
        for m in ms:
            mr=reverse(m,k)
            for u in ([m] if mr==m else [m,mr]):
                check(int.from_bytes(data[off:off+4],'little')==u and not seen[u],'middle',i,u)
                seen[u]=1
                off+=4
                counts=np.frombuffer(data,'<u2',high,off)
                off+=high*2
                cum=counts.cumsum(dtype=np.uint64)
                q=int(cum[-1])
                check(p+q<=total and int(counts.max())<=1<<(a-1),'selection',u)
                length[u]=counts
                offset[u,0]=p
                offset[u,1:]=p+cum[:-1]
                values[p:p+q]=np.frombuffer(data,'<u8',q,off)
                p+=q
                off+=8*q
        check(off==len(data) and p-start==n,'sidecar size',i)
        del data
        if i%32==0:print('Loaded through',i,'entries',p,flush=True)
    check(all(seen) and p==total,'missing entries')
    fn=ct.CDLL(str(o.library.resolve())).compare_values
    P,W,I=ct.c_void_p,ct.c_uint64,ct.c_uint
    fn.argtypes=[P,W,P,P,P,I,I]
    fn.restype=W
    done=0
    for i,(n,h,digest) in sorted(parts.items()):
        name=o.coefficients/f'Q{k-1:02}w{2*k-2:02}l{o.bottom:02}b{o.block:02}-{i:05}.npy'
        old=np.load(name,allow_pickle=False,mmap_mode='r')
        check(old.dtype==np.uint64 and old.shape==(h,n) and old.flags.c_contiguous,'old shape',i)
        actual=sha256(memoryview(old).cast('B') if n else b'').hexdigest()
        check(actual==digest,'coefficient hash',i)
        col,first=divmod(i*rows,1<<(k-1))
        check(first+rows<=1<<(k-1) and col<high,'bad block',i)
        base=first*high+col
        match=fn(old[-1].ctypes.data,n,values.ctypes.data,
                 offset.ctypes.data+base*8,length.ctypes.data+base*2,high,rows)
        check(match==n,'low-word comparison',i,match,n)
        done+=n
        if i%32==31:print('Compared through',i,'entries',done,flush=True)
        del old
    check(done==total,'incomplete comparison')
    print('Every common residue modulo 2^64 agrees.',flush=True)

def main(o):
    k=o.k
    check(3<=k<=19 and k%2 and 1<=o.bottom<k and k-1<=o.block<=k-1+(k-1)//2,'parameters')
    ix=overlap_logs(o)
    parts=coefficients(o)
    total=reps(2*k-2,k-1)
    check(sum(x[1] for x in ix.values())==sum(x[0] for x in parts.values())==total,'coverage')
    print('Q',k-1,'width',2*k-2,'middle blocks',len(ix),'coefficient parts',len(parts),'common masks',total,flush=True)
    if o.overlap and o.library and o.coefficients:
        compare(o,ix,parts,total)
    else:
        check(not (o.overlap or o.library or o.coefficients),'paths')
        print('Log coverage agrees. No payload comparison requested.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('logs',type=Path,nargs='+')
    p.add_argument('--source',type=Path,nargs='+',required=True)
    p.add_argument('--k',type=int,default=19)
    p.add_argument('--bottom',type=int,default=16)
    p.add_argument('--block',type=int,default=25)
    p.add_argument('--overlap',type=Path)
    p.add_argument('--coefficients',type=Path)
    p.add_argument('--library',type=Path)
    main(p.parse_args())
