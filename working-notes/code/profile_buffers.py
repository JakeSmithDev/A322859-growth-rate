"""Independent checks of the large per-set multiplicity tables.

Pass the directories used by spectrum.py and coefficient_join.py. No CUDA
or compiled helper is required here. Row order is verified by an independent
mask enumeration and all one-score factorial moments are tested per set.
"""
import argparse
from math import comb,factorial
from pathlib import Path
import numpy as np
from defects import parts,hist_dtype,name,digest
from coefficient_check import reps

REV=np.array([int(f'{v:016b}'[::-1],2) for v in range(1<<16)],np.uint32)

def check(k,w,folder,coeff):
    pats=list(parts(k))
    fact=factorial(k)
    rows=np.load(folder/name(w,k),mmap_mode='r',allow_pickle=False)
    f=np.load(coeff/f'F{k:02}w{2*k+1:02}.npy',mmap_mode='r',allow_pickle=False)
    assert f.shape==(comb(2*k,k-1),) and f.dtype==np.uint64
    m=reps(w,k)-(reps(w,k-1) if k>1 else 0)
    assert rows.shape==(m,len(pats)) and rows.dtype==hist_dtype(k)
    assert fact*len(pats)<2**64 and fact*2**k<2**64
    by_profile=np.array([[sum(comb(j,r) for j in p) for r in range(2,k+1)]
                         for p in pats],dtype=np.uint64)
    by_length=np.array([[comb(j,r)*factorial(k-r) for r in range(2,k+1)]
                         for j in range(k+1)],dtype=np.uint64)
    right_mask=(1<<k)-1
    windows=[(right_mask<<s)&0xffffffff if s>=0 else right_mask>>(-s)
             for s in range(1-k,w)]
    anchor=pos=0
    for base in range(0,1<<(w-1),1<<18):
        codes=2*np.arange(base,min(1<<(w-1),base+(1<<18)),dtype=np.uint32)+1
        x=codes[np.bitwise_count(codes)==k]
        rev=(REV[x&65535]<<16)|REV[x>>16]
        selected=x<=(rev//(rev&(-rev)))
        target=f[anchor:anchor+len(x)][selected]
        anchor+=len(x)
        x=x[selected]
        if not len(x):continue
        data=np.asarray(rows[pos:pos+len(x)],dtype=np.uint64)
        pos+=len(x)
        if not np.array_equal(data[:,0],target):
            raise ArithmeticError(('F',w,k,pos))
        if data.max()>fact or np.any(data.sum(axis=1)!=fact):
            raise ArithmeticError(('total',w,k,pos))
        if k==1:continue
        histogram=np.zeros((len(x),k+1),np.uint64)
        ix=np.arange(len(x))
        for mask in windows:
            lengths=np.bitwise_count(x&np.uint32(mask))
            histogram[ix,lengths]+=1
        lhs=data@by_profile
        rhs=histogram@by_length
        if not np.array_equal(lhs,rhs):
            raise ArithmeticError(('moment',w,k,pos))
    assert pos==m and anchor==comb(w-1,k-1)
    if k==13 and w==27:
        # Smaller table: direct search on the first six offsets, separate
        # evaluation with the moment method on the other ten offsets.
        count=reps(26,k)-reps(26,k-1)
        smaller=rows[:count]
        for j in range(16):
            path=(folder/name(26,k)).with_suffix(f'.part{j}of16.npy')
            old=np.load(path,allow_pickle=False,mmap_mode='r')
            if old.dtype!=rows.dtype or not np.array_equal(old,smaller[j::16]):
                raise ArithmeticError(('narrower profile',j))
        print('width 26 prefix',count,digest(smaller),flush=True)
    print('verified',k,w,pos,len(pats),pos*(k-1),digest(rows),flush=True)
    return pos,pos*(k-1)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True,help='histograms')
    parser.add_argument('--coeff',type=Path,required=True,help='F tables')
    parser.add_argument('--first',type=int,default=1)
    parser.add_argument('--last',type=int,default=15)
    o=parser.parse_args()
    assert 1<=o.first<=o.last<=15
    profiles=moments=0
    for k in range(o.first,o.last+1):
        p,m=check(k,min(2*k+1,30),o.out,o.coeff)
        profiles+=p
        moments+=m
    print('Agreement with anchored F entries',profiles)
    print('Single-label moment identities',moments)

if __name__=='__main__':main()
