"""Auxiliary counts avoiding positive integer multiples of (2,2).
This statistic is not obtained by reducing (2,2) to (1,1).
"""
import argparse
from math import factorial
from operator import mul
from pathlib import Path
import numpy as np
from cuda_driver import Cuda

def sets(n,k,exact=True):
    for i in range(0,1<<n,1<<19):
        a=np.arange(i+(not exact),min(i+(1<<19),1<<n),1 if exact else 2,dtype=np.uint32)
        if exact:yield a[np.bitwise_count(a)==k]
        else:yield a[np.bitwise_count(a)<=k]

def table(c,k,w):
    code=Path(__file__).with_suffix('.cu').read_text(encoding='ascii')
    f,=c.load(f'#define K {k}\n#define WID {w}\n'+code,['slots'])
    req=np.concatenate(list(sets(w,k,False)))
    arr=np.zeros(1<<w,np.uint64)
    batch=1<<min(18,29-k)
    with c.upload(req) as masks,c.buf(batch*8) as out:
        for lo in range(0,len(req),batch):
            z=min(batch,len(req)-lo)
            out.clear(z*8)
            c.launch(f,((z*2**(k-1)+127)//128),128,[masks.at(lo*4),out,z])
            arr[req[lo:lo+z]]=out.get(z,np.uint64)
    assert arr[1]==1
    for j in range(1,w):
        a=arr[1<<j::2<<j]
        a[:]=arr[1::2][:len(a)]
    for j in range(w):
        z=arr.reshape(-1,2,1<<j)
        z[:,1]-=z[:,0]
    return arr

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--last',type=int,default=24)
    p.add_argument('--device',type=int,default=0)
    o=p.parse_args()
    assert 2<=o.last<=27
    print('n u v count')
    prev=None
    with Cuda(o.device) as c:
        for k in range(1,(o.last+1)//2+1):
            arr=table(c,k,min(2*k+1,o.last))
            for n in (2*k-1,2*k):
                if n<2 or n>o.last:continue
                a=0
                for s in sets(n,k):
                    if not len(s):continue
                    x=arr[s]
                    y=(prev if n%2 else arr)[s^((1<<n)-1)]
                    assert x.min()>=1 and x.max()<=factorial(k)
                    assert y.min()>=1 and y.max()<=factorial(n-k)
                    if factorial(k)*factorial(n-k)<2**64:
                        a+=sum(map(int,x*y))
                    else:
                        a+=sum(map(mul,map(int,x),map(int,y)))
                print(n,2,2,a,flush=True)
            prev=arr
if __name__=='__main__':main()
