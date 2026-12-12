"""Merge integer subtotals, including independently assigned pieces.
Usage: python code/diagonal_read.py data/diagonal-sum18.txt
Use --through to read a completed initial segment of a larger calculation.
"""
import argparse
from pathlib import Path
from math import factorial
from coefficient_check import reps

ROOT=Path(__file__).resolve().parents[1]
MASK=1<<64
MOD=65535
def recover(logs,through=None):
    header=None
    seen=set()
    for path in logs:
        lines=path.read_text(encoding='ascii').splitlines()
        fields=lines[0].split()
        assert fields[0]=='ordinary'
        if header is None:
            header=fields
            k,low,chunk,n,g,crt=(int(fields[i]) for i in (1,2,4,6,8,10))
            assert n==reps(k,k) and g==(n+chunk-1)//chunk and crt in (0,1)
            if through is None:through=k
            assert low<=through<=k<=26
            needed=(reps(through,through)+chunk-1)//chunk
            a=[0]*(k+1)
            b=[0]*(k+1)
        assert header==fields
        for line in lines[1:]:
            terms=line.split()
            if not terms or terms[0]=='finished':continue
            assert terms[0]=='piece' and terms[4]=='residues' and terms[-2]=='seconds'
            i,p,q=map(int,terms[1:4])
            assert p==i*chunk<q==min(n,p+chunk) and 0<=i<g
            if i>=needed:continue
            assert i not in seen
            seen.add(i)
            nums=terms[5:-2]
            assert len(nums)==k-low+1
            for j,pair in enumerate(nums,low):
                x,y=map(int,pair.split('/'))
                assert 0<=x<MASK and 0<=y<MOD
                if p>=reps(j,j):assert x==y==0
                a[j]=(a[j]+x)%MASK
                b[j]=(b[j]+y)%MOD
    assert seen==set(range(needed))
    A=dict(tuple(map(int,row.split())) for row in (ROOT/'data/counts.txt').read_text().splitlines())
    known={0:1,1:1,2:1,3:3}
    for row in (ROOT/'data/minima.txt').read_text().splitlines()[1:]:
        f=row.split()
        j=int(f[2])
        if f[1]=='larger' and int(f[6])==(1<<j)-1:known[j]=int(f[4])
    print('top',k,'from',low,'through',through,'pieces',len(seen))
    print('n residue_64 residue_65535 b')
    results={}
    for j in range(low,through+1):
        # 2^64 = 1 (mod 65535).
        value=a[j]+MASK*((b[j]-a[j])%MOD) if crt else a[j]
        if j<=24:bound=factorial(j)
        else:bound=A[j] # monotonicity of the finite probabilities
        assert 0<value<=bound<MASK*(MOD if crt else 1)
        assert value<=A[j]
        if j in known:assert value==known[j]
        results[j]=value
        print(j,a[j],b[j],value)
    print('Residues and overlapping counts agree.')
    return results

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('logs',nargs='+',type=Path)
    p.add_argument('--through',type=int)
    o=p.parse_args()
    recover(o.logs,o.through)
if __name__=='__main__':main()
