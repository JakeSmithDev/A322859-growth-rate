"""Prepare the auxiliary k=16, T=8 comparison in Section 12 from T=6."""
from pathlib import Path
import argparse
import numpy as np
from meet import tables,key,save_table
from recount import digest

def prepare(folder):
    A,B=next((A,B) for t,c,A,B in tables(16,6,33) if t==8 and c==16)
    a,b=next(tables(16,8,33))[2:]
    rows=np.load(folder/(key(16,8,16,33,6)+'.npy'),mmap_mode='r',allow_pickle=False)
    idx=np.searchsorted(B,b)
    if not (np.array_equal(A,a) and np.array_equal(B[idx],b) and
            rows.shape==(len(A),len(B)) and rows.dtype==np.dtype('<u8')):
        raise ArithmeticError('index mismatch')
    dest=folder/(key(16,8,16,33,8)+'.npy')
    if dest.exists():
        v=np.load(dest,mmap_mode='r',allow_pickle=False)
        if v.shape!=(len(a),len(b)) or not np.array_equal(v,rows[:,idx]):
            raise ArithmeticError('existing auxiliary table disagrees')
    else:save_table(dest,rows[:,idx])
    print(dest.name,len(a),len(b),digest(dest,(len(a),len(b))))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    prepare(p.parse_args().out)
