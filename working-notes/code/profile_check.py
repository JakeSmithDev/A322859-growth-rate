"""Compare all archived profile checks and the total distributions.
This script uses the standard library. Repeating checks of the large raw
arrays themselves is a separate step in profile_buffers.py.
"""
from math import factorial
from pathlib import Path
import re
from coefficient_check import reps
from defects_check import read

DATA=Path(__file__).resolve().parents[1]/'data'

def records(name):
    return [line.split() for line in (DATA/(name+'.txt')).read_text(encoding='ascii').splitlines() if line.strip()]

def nprofiles(w,k):
    return reps(w,k)-(reps(w,k-1) if k>1 else 0)

def partition_count(k):
    a=[1]+[0]*k
    for j in range(1,k+1):
        for i in range(j,k+1):a[i]+=a[i-j]
    return a[-1]

def main():
    profiles={}
    def match(w,k,n,bins,dig):
        assert n==nprofiles(w,k) and bins==partition_count(k)
        assert re.fullmatch('[0-9a-f]{64}',dig)
        if (w,k) in profiles:assert profiles[w,k]==dig
        profiles[w,k]=dig
    labels=set()
    for name in ('def-pre','def-12'):
        for row in records(name):
            assert row[0]=='saved'
            k,w,n,b=map(int,row[1:5])
            match(w,k,n,b,row[5])
            labels.add(k)
    assert labels==set(range(1,13))
    checked={}
    for tag in ('pre','test','stage','fill','check','to14','to15'):
        parts_seen=set()
        active=None
        for row in records('spectrum-'+tag):
            if row[0]=='classes':
                k,w,n,m,b=map(int,row[-5:])
                assert n==reps(w,k) and m==nprofiles(w,k) and b==partition_count(k)
                active=k,w,n,m,b
            elif row[:2]==['sums','pairs']:
                assert int(row[2])==n*2**(k-1)
            elif row[0]=='profile':
                assert active and list(map(int,row[1:5]))==[k,w,m,b]
                match(w,k,m,b,row[5])
                parts_seen.add(k)
            elif row[0] in ('matched','reserved','created'):
                assert int(row[1])==k
                piece,c=int(row[2]),int(row[3])
                if w!=26:
                    assert piece==0 and c==m and profiles[w,k]==row[4]
                else:
                    assert 0<=piece<16 and c==(m+15-piece)//16
                    if tag=='fill':
                        assert piece not in checked
                        checked[piece]=(c,row[4])
                    elif tag=='check':
                        assert row[0]=='matched' and checked[piece]==(c,row[4])
                        labels.add(13+piece)
        expected={'pre':set(range(1,13)),'stage':set(range(1,13)),
                  'test':{12},'fill':{13},'check':{13},'to14':{13,14},'to15':{15}}
        assert parts_seen==expected[tag]
    assert len(checked)==16 and labels==set(range(1,29))
    num=0
    for i in range(16):
        r,=records(f'def-13-part{i%2}-{i}')
        assert r[0]==('saved' if i<6 else 'existing')
        assert r[1:3]==['13','26'] and (int(r[3]),r[5])==checked[i] and r[4]=='101'
        if i<6:num+=int(r[3])
    n12=sum(nprofiles(2*k+1,k) for k in range(1,13))
    print('Direct permutations and moments, k=1..12, sets',n12)
    print('Direct permutations and moments, k=13, width=26, sets',num,'of',nprofiles(26,13))
    full=records('profile-buffers')
    early=records('profile-early')
    assert full[:12]==early[:12]
    nsets=nmom=0
    for row in full:
        if row[0]=='width':
            assert row[1:3]==['26','prefix']
            match(26,13,int(row[3]),101,row[4])
        elif row[0]=='verified':
            k,w,n,b,m=map(int,row[1:6])
            assert m==n*(k-1)
            match(w,k,n,b,row[6])
            nsets+=n;nmom+=m
    assert len(profiles)==16 and nsets==sum(nprofiles(min(2*k+1,30),k) for k in range(1,16))
    assert int(full[-2][-1])==nsets and int(full[-1][-1])==nmom
    print('F tests',nsets,'single-label moment tests',nmom)
    previous={}
    for top in (22,24,26,30):
        counts=read(DATA/f'defects{top}.txt')
        assert len(counts)==top+1
        for j,a in previous.items():assert a==counts[j]
        done=set()
        for row in records(f'defects-pair{top}'):
            if row[0]=='histogram':
                k,w,n=map(int,row[1:4])
                assert w==min(2*k+1,max(top,26))
                match(w,k,n,partition_count(k),row[4])
            elif row[0]=='counts':
                j,num,v,t,f=map(int,row[1:])
                assert j not in done
                done.add(j)
                assert num==len(counts[j]) and v==counts[j][()] and t==counts[j].get((2,),0)
                assert f==sum(counts[j].values())==factorial(j)
        assert done==set(range(2,top+1))
        print('Counts through',top,'nonempty bins at last n',len(counts[top]))
        previous=counts
    assert len(profiles)==16
    print('All profile logs and overlapping distributions agree.')

if __name__=='__main__':main()
