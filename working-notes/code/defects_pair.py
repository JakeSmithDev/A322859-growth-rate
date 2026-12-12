"""Pair complete parity profiles into exact score-multiplicity distributions.
Use the folder passed to defects.py. Partial runs use --last with the same
--end as the original histogram computation. The file for n=0 has no repeats.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
from math import factorial,comb
from pathlib import Path
import numpy as np
from defects import hist_info,hist_dtype,parts,digest,examine,masks,name
from direct import canonical,sets

root=Path(__file__).resolve().parents[1]
counts={int(k):int(x) for k,x in (q.split() for q in (root/'data/counts.txt').read_text().splitlines())}

class Profile:
    def __init__(self,k,o):
        self.k=k
        w=min(o.end,2*k+1)
        self.words=masks(w,k)
        self.pats=hist_info(k)[0]
        path=o.out/name(w,k)
        if path.exists():
            rows=np.load(path,allow_pickle=False)
        else:
            mod=o.split
            rows=np.zeros((len(self.words),len(self.pats)),hist_dtype(k))
            for i in range(mod):
                p=path.with_suffix(f'.part{i}of{mod}.npy')
                data=np.load(p,allow_pickle=False)
                assert data.dtype==rows.dtype and data.shape==rows[i::mod].shape
                rows[i::mod]=data
        examine(rows,k,len(self.words))
        print('histogram',k,w,len(rows),digest(rows),flush=True)
        self.data=np.ascontiguousarray(rows,dtype=np.uint64)
        self.index=np.zeros(1<<w,dtype=np.uint32)
        self.index[self.words]=np.arange(len(self.words),dtype=np.uint32)
    def at(self,x):
        codes=canonical(x)
        idx=self.index[codes]
        assert np.array_equal(self.words[idx],codes)
        return idx

def aggregate(func,n,a,b,t):
    p,q=len(a.pats),len(b.pats)
    even=(n%2==0)
    alls=(1<<n)-1
    def worker(s):
        x=a.at(s)
        y=b.at(s^alls)
        v=np.empty((p,q,2),np.uint64)
        ret=func(a.data.ctypes.data,b.data.ctypes.data,x.ctypes.data,y.ctypes.data,
                 len(s),p,q,v.ctypes.data)
        assert ret==0
        return v,len(s)
    total=np.zeros((p,q),object)
    cases=0
    with ThreadPoolExecutor(max_workers=t) as pool:
        for res,c in pool.map(worker,(u for u in sets(n,a.k,even) if len(u))):
            total+=res[:,:,0].astype(object)+(res[:,:,1].astype(object)<<64)
            cases+=c
    assert cases*(1+even)==comb(n,a.k)
    if even:total=total+total.T
    assert int(total.sum())==factorial(n) and int(total[0,0])==counts[n]
    out=Counter()
    for i,A in enumerate(a.pats):
        for j,B in enumerate(b.pats):
            v=int(total[i,j])
            assert 0<=v<=factorial(n)
            if v:out[tuple(sorted(A+B))]+=v
    assert sum(out.values())==factorial(n)
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--save',type=Path,required=True)
    p.add_argument('--end',type=int,default=26)
    p.add_argument('--last',type=int,default=26)
    p.add_argument('--threads',type=int,default=12)
    p.add_argument('--split',type=int,default=16,help="number of pieces if a file is split")
    o=p.parse_args()
    assert 2<=o.last<=o.end<=26
    lib=ct.CDLL(str(o.lib.resolve()))
    func=lib.defects_pair
    func.argtypes=[ct.c_void_p]*4+[ct.c_uint]*3+[ct.c_void_p]
    result=['0 - 1','1 - 1']
    prev=None
    for k in range(1,(o.last+1)//2+1):
        prof=Profile(k,o)
        for n,b in [(2*k-1,prev),(2*k,prof)]:
            if b is None or n>o.last:continue
            sums=aggregate(func,n,prof,b,o.threads)
            print('counts',n,len(sums),sums[()],sums[2,],sum(sums.values()),flush=True)
            for blocks,x in sorted(sums.items()):
                labels=','.join(map(str,blocks)) or '-'
                result.append(f'{n} {labels} {x}')
        prev=prof
    o.save.write_text('\n'.join(result)+'\n',encoding='ascii',newline='\n')

if __name__=='__main__':main()
