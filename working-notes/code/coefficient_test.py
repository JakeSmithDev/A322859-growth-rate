"""Check the CUDA coefficient calculation by uncontracted slot sums.
This test includes 36-bit masks, and the working residues are mod 2^64.
"""
import argparse
import numpy as np
from cuda_driver import Cuda
import coefficient as e

def direct(k,x):
    # All slot masks, without translation or reflection.
    r=np.arange(1,1<<k,dtype=np.uint64)
    p=np.zeros((k+1,len(r)),np.uint64)
    p[0]=1
    for s in range(1-k,x.bit_length()):
        v=x>>s if s>=0 else x<<(-s)
        a=np.bitwise_count(r&v)
        for j in range(k,0,-1):p[j]+=a*p[j-1]
    even=np.bitwise_count(r)%2==k%2
    return (int(p[k,even].sum())-int(p[k,~even].sum()))%(1<<64)

def trial(c,k,w,low,words):
    assert all(0<x<1<<w and x.bit_count()<=k for x in words)
    f,=c.load(e.code(k,w,low),['coefficient'])
    q=e.generate(c,f,np.array(words,np.uint64),k,low)
    print('width',w,'low',low,'top',k)
    for i,x in enumerate(words):
        for j in range(low,k+1):
            if x.bit_count()>j:continue
            r=direct(j,x)
            if int(q[j-low,i])!=r:raise ArithmeticError((j,x,r,q[j-low,i]))
            print(j,x,r,flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--device',type=int,default=0)
    o=p.parse_args()
    with Cuda(o.device) as c:
        trial(c,8,15,1,[1,3,7,0x513,0x2809,0x5555])
        trial(c,14,27,13,[1,3,0x291d8a7,0x4101111])
        trial(c,18,33,16,[1,3,0x10102f8c1,0x155555555])
        trial(c,18,35,17,[1,3,0x404941d29,(1<<34)|65535])
        trial(c,18,36,18,[1,3,0x800000001,0xaa55cca51,(1<<35)|131071])
    print('All tested slot sums agree.')

if __name__=='__main__':main()
