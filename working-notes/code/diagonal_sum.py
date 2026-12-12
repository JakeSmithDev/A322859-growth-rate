"""Counts for the ordinary difference, using both subset sums at once.
A direct generator of integer subtotals. Merge logs with diagonal_read.py.
"""
from pathlib import Path
import argparse
import time
import sys
import numpy as np
from coefficient import number,reversal
from cuda_driver import Cuda

def representatives(k):
    masks=np.arange(1,1<<k,2,dtype=np.uint64)
    ans=masks[masks<=reversal(masks)].astype(np.uint32)
    assert len(ans)==number(k,k)
    return ans

def source(k,low,residues):
    cuts=[0]*(k+1)
    e=[1]+[0]*k
    for j in range(2*k-1):
        c=1+j//2
        for h in range(k,0,-1):
            e[h]+=c*e[h-1]
            if e[h]<2**32:
                assert cuts[h]==j
                cuts[h]=j+1
    short=' || '.join(f'(l=={l} && i<{cuts[l]})' for l in range(1,k+1))
    head=(f'#define SIZE {k}\n#define LOW {low}\n#define RESIDUES {int(residues)}\n'
          f'#define SHORT(i,l) ({short})\n')
    return head+Path(__file__).with_suffix('.cu').read_text(encoding='ascii')

def run(c,k,low,o):
    start=time.perf_counter()
    masks=representatives(k)
    n=len(masks)
    groups=(n+o.chunk-1)//o.chunk
    print('ordinary',k,low,'chunk',o.chunk,'masks',n,'groups',groups,'crt',int(o.crt),flush=True)
    kernels={}
    with c.upload(masks) as inputs,c.buf(16*(k-low+1)) as out:
        for index,base in enumerate(range(0,n,o.chunk)):
            if index<o.first or (o.last is not None and index>o.last):continue
            if index%o.mod!=o.offset:continue
            timer=time.perf_counter()
            stop=min(n,base+o.chunk)
            lo=max(low,int(masks[base]).bit_length())
            if lo not in kernels:
                kernels[lo],=c.load(source(k,lo,o.crt),['diagonal_sum'])
            a=[0]*(k-low+1)
            b=[0]*(k-low+1)
            # At most 2^29 terms, including unused grid squares in this band.
            nx=(stop+127)//128
            height=min(16384,(1<<29)//(256*nx))
            assert height>0 and (2*65535)*(4*k*k)*(1<<29)<2**64
            for j in range(base,stop,height):
                h=min(height,stop-j)
                out.clear()
                c.launch(kernels[lo],((j+h+127)//128,2*h),128,[inputs,j,out])
                partial=out.get((k-lo+1,2),np.uint64)
                for i,(u,v) in enumerate(partial,lo-low):
                    a[i]=(a[i]+int(u))%(1<<64)
                    b[i]=(b[i]+int(v))%65535
            elapsed=time.perf_counter()-timer
            print('piece',index,base,stop,'residues',
                *(str(u)+'/'+str(v) for u,v in zip(a,b)),'seconds',round(elapsed,4),flush=True)
            print('piece',index,'of',groups,'nominal Gterms/sec',round((stop*(stop+1)-base*(base+1))/1e9/elapsed,3),
                  file=sys.stderr,flush=True)
    print('finished',k,'seconds',round(time.perf_counter()-start,4),flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--top',type=int,default=18)
    p.add_argument('--bottom',type=int,default=1)
    p.add_argument('--device',type=int,default=0)
    p.add_argument('--mod',type=int,default=1)
    p.add_argument('--offset',type=int,default=0)
    p.add_argument('--chunk',type=int,default=1<<15)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--last',type=int)
    p.add_argument('--crt',action=argparse.BooleanOptionalAction,default=True)
    o=p.parse_args()
    if not (1<=o.bottom<=o.top<=(26 if o.crt else 20) and o.chunk>0 and 0<=o.offset<o.mod):
        p.error('inconsistent parameters')
    with Cuda(o.device) as c:run(c,o.top,o.bottom,o)
if __name__=='__main__':main()
