"""Rebuild and verify any initial range of the main cut tables.

python code/recount.py --out PATH --last 12
python code/recount.py --out PATH --last 12 --generate --join

Generation requires CUDA, NVRTC and cuBLAS. --join uses the CPU helper
libraries created by build_native.py. --digest-out is for recording a new
reference run. Without it, byte digests are compared to the archive.
"""
import argparse
import hashlib
from math import comb
from pathlib import Path
import subprocess
import sys
import numpy as np
from build_native import ROOT,EXT
from meet import default_T,key

def plan(k):
    width=2*k+int(k!=18)
    T=8 if k==18 else default_T(k)
    for t in range(T,k//2+1):
        u=k-t
        for c in range(k,(width-u if t==T else k)+1):
            a=comb(c,t)
            b=comb(width-c-1-int(t==T),u-1-int(t==T))
            yield key(k,t,c,width,T),(a,b)

def run(cmd):
    print('running',cmd[0],*cmd[1:],flush=True)
    p=subprocess.run([sys.executable,'-u',str(ROOT/'code'/cmd[0]),*map(str,cmd[1:])],
                     cwd=ROOT,check=True,stdout=subprocess.PIPE,encoding='ascii')
    print(p.stdout,end='',flush=True)
    return p.stdout

def generate(k,out,device):
    common=['--out',out,'--device',device]
    def done(name):return (out/(name+'.npy')).is_file()
    missing=[name for name,_ in plan(k) if not done(name)]
    if not missing:return
    def needed(t,lo,hi):
        return any(lo<=c<=hi and not done(key(k,t,c,2*k+int(k!=18),8 if k==18 else default_T(k)))
                   for c in range(lo,hi+1))
    if k<=16:
        run(['meet.py','--first',k,'--last',k,*common])
    elif k==17:
        for t in (7,8):
            if needed(t,17,17):
                run(['meet.py','--first',17,'--last',17,'--only',t,'--cut',17,'--large',*common])
        if needed(7,18,25):
            run(['bundle.py','--k',17,'--lo',18,'--hi',25,*common])
    else:
        if needed(9,18,18):
            run(['middle.py','--k',18,'--T',8,'--workspace',900,'--tile',6144,
                 '--capacity',57344,*common])
        for a,b in [(18,18),(19,19),(20,20),(21,26)]:
            if needed(8,a,b):
                run(['fold.py','--k',18,'--T',8,'--end-even','--lo',a,'--hi',b,*common])

def digest(path,shape):
    m=np.load(path,mmap_mode='r',allow_pickle=False)
    if m.shape!=shape or m.dtype!=np.dtype('<u8'):
        raise ArithmeticError((path,m.shape,m.dtype,shape))
    h=hashlib.sha256()
    # Row-major little-endian uint64 payload, no NumPy header.
    step=max(1,(16*1024**2)//(8*m.shape[1]))
    for i in range(0,len(m),step):
        h.update(memoryview(np.ascontiguousarray(m[i:i+step])).cast('B'))
    return h.hexdigest()

def joins(last,out,lib,threads):
    def cmd(name):
        return [name+'.py','--out',out,'--lib',lib/(name+EXT),'--last',last,
                '--first',4,'--threads',threads]
    def table(text):
        return {int(line.split()[0]):int(line.split()[1])
                for line in text.splitlines() if line and line[0].isdigit()}
    fast=run(cmd('combine_fast')+(['--end-even','--T-last',8] if last==18 else []))
    orbits=run(cmd('orbits'))
    expected=table((ROOT/'data'/'counts.txt').read_text(encoding='ascii'))
    expected={k:v for k,v in expected.items() if 8<=k<=2*last}
    if table(fast)!=expected or table(orbits)!=expected:
        raise ArithmeticError('recombined counts differ')
    if last>=12:
        run(['spot.py','--verify',ROOT/'data'/'spot-values.txt','--out',out,'--last',last])
    print('Both CPU recombinations agree with the reported counts through',2*last)

def main():
    p=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--last',type=int,default=12,help='largest k, giving counts through 2k')
    p.add_argument('--generate',action='store_true',help='generate missing tables on a CUDA device')
    p.add_argument('--join',action='store_true',help='use both native recombinations and stored spot checks')
    p.add_argument('--device',type=int,default=0)
    p.add_argument('--libdir',type=Path,default=ROOT/'tmp'/'native')
    p.add_argument('--threads',type=int,default=12)
    p.add_argument('--digest-out',type=Path,help='record reference hashes instead of checking them')
    a=p.parse_args()
    if not 4<=a.last<=18 or a.threads<=0:p.error('requires 4 <= k <= 18 and positive threads')
    out=a.out.resolve()
    if a.generate:out.mkdir(parents=True,exist_ok=True)
    if not a.digest_out:
        entries=(ROOT/'data'/'table-sha256.txt').read_text(encoding='ascii').splitlines()
        expected={name:(int(r),int(c),h) for name,r,c,h in map(str.split,entries)}
    lines=[]
    for k in range(4,a.last+1):
        if a.generate:generate(k,out,a.device)
        count=0
        for name,shape in plan(k):
            h=digest(out/(name+'.npy'),shape)
            if not a.digest_out and (*shape,h)!=expected[name]:
                raise ArithmeticError(('wrong table digest',name,h))
            lines.append(f'{name} {shape[0]} {shape[1]} {h}\n')
            count+=shape[0]*shape[1]
        print('k',k,'entries',count,'hashes',('computed' if a.digest_out else 'match'),flush=True)
    if a.digest_out:
        a.digest_out.write_bytes(''.join(lines).encode('ascii'))
    if a.join:joins(a.last,out,a.libdir.resolve(),a.threads)

if __name__=='__main__':main()
