"""Compare the raw exact outputs and export one unambiguous table of a(n).
Run at the project root. Only standard-library Python is required.
"""
from pathlib import Path
import argparse
import collections
import hashlib
import math

DATA=Path('data')
GIVEN=Path('code/given')

def words(path):
    return [line.split() for line in path.read_text(encoding='ascii').splitlines()
            if line.strip()]

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--last',type=int,choices=(32,34,36),default=36)
    parser.add_argument('--save',type=Path)
    args=parser.parse_args()
    N=args.last
    for f,expected in [('verify.py','2b0631c83a3659a4671ea2e9f1d84206e757e178776854c7861a20d383504e1f'),
                       ('results-columns.txt','8f32e40928c856102fe47c254f395e4362ead5f66cd1b654e5f082f520d2d47e'),
                       ('results-rows.txt','8f32e40928c856102fe47c254f395e4362ead5f66cd1b654e5f082f520d2d47e')]:
        if hashlib.sha256((GIVEN/f).read_bytes()).hexdigest()!=expected:
            raise ArithmeticError(f'{f} changed from the supplied archive')
    print('Three inputs match SHA-256 hashes taken from the supplied archive.')
    counts={}
    def ingest(path,first,last,kind='table'):
        rows=words(path)
        if kind=='orbits':rows=[r for r in rows if not r[0].startswith('k=')]
        if kind=='slopes':rows=[r[2:] for r in rows if r[:2]==['2','1']]
        if kind=='moments':rows=[r[:2] for r in rows[1:]]
        if [int(r[0]) for r in rows]!=list(range(first,last+1)):
            raise ArithmeticError((path,'missing or extra indices'))
        for ns,vs in rows:
            n,v=int(ns),int(vs)
            if v!=counts.setdefault(n,v) or not 0<v<=math.factorial(n):
                raise ArithmeticError((path,n,v,counts[n]))
        print(f'{path.name} {first}..{last} verified')
    for name in ['results-rows.txt','results-columns.txt']:
        ingest(GIVEN/name,0,20)
    ingest(DATA/'slope-counts.txt',0,18,'slopes')
    for end in [22,24]:
        ingest(DATA/f'direct{end}.txt',0,end)
    ingest(DATA/'moments.txt',4,22,'moments')
    ingest(DATA/'meet-counts28.txt',8,28)
    ingest(DATA/'meet-counts30.txt',28,30)
    ingest(DATA/'alternate-counts28.txt',24,28)
    ingest(DATA/'fast-counts30.txt',8,30)
    for end in range(32,N+1,2):
        for stem in ['fast-counts','orbits']:
            ingest(DATA/f'{stem}{end}.txt',8 if end==32 else end-1,end,stem)
    if sorted(counts)!=list(range(N+1)):raise ArithmeticError('missing indices')
    for m in range(1,N+1):
        for n in range(1,N+1-m):
            if counts[m+n]<counts[m]*counts[n]:
                raise ArithmeticError((m,n,'product'))
    print('All product inequalities verified.')
    check=collections.Counter()
    for k,kind,mask,f in words(DATA/'spot-values.txt'):
        k,mask,f=int(k),int(mask),int(f)
        if k>N//2:continue
        if kind=='spaced' and f!=counts[k]:
            raise ArithmeticError((k,f))
        if mask.bit_count()!=k or not 1<=f<=math.factorial(k):
            raise ArithmeticError((k,mask,f))
        check[k]+=1
    table={int(row[0]):int(row[1]) for row in words(DATA/f'spot-through{N//2}.txt')
           if row[2:]==['entries','match']}
    if set(check)!=set(range(12,N//2+1)) or dict(check)!=table:
        raise ArithmeticError((check,table))
    print(sum(check.values()),'CPU spot checks logged, all even-spacing identities verified.')
    out=''.join(f'{n} {counts[n]}\n' for n in range(N+1))
    if args.save:args.save.write_bytes(out.encode('ascii'))
    print(f'a(0..{N}), SHA-256 of LF-delimited table =',hashlib.sha256(out.encode('ascii')).hexdigest())
    print(out,end='')
if __name__=='__main__':main()
