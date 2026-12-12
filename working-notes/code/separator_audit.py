"""Compare the score-cut tests in data. No large buffers or GPU are needed."""
from pathlib import Path
from full_alphabet import evaluate
import argparse
from separator_read import check,middles,sizes,reverse

data=Path(__file__).resolve().parents[1]/'data'
def rows(name):
    return [s.split() for s in (data/name).read_text(encoding='ascii').splitlines() if s.strip()]

def trial(name,k,samples,ids=None):
    a=rows(name)
    check(a[0][0:2]==['separator',str(k)] and a[-1][:2]==['done',str(k)],name)
    chunk=int(a[0][3])
    universe=middles(k)
    result=[]
    matches=0
    for j in range(1,len(a)-1,5):
        prefix,i,length,lo,hi,u,digest=a[j]
        i=int(i)
        if ids is None:
            ms=universe[i*chunk:(i+1)*chunk]
            check(prefix=='block',name)
        else:
            ms=ids
            check(prefix=='pilot' and len(a)==7,name)
        check([int(length),int(lo),int(hi)]==[len(ms),ms[0],ms[-1]],name)
        q=sum(3 if t==reverse(t,k) else 5 for t in ms)
        check(int(u)==samples*q,name,'sample size')
        matches+=int(u)
        want=sizes(ms,k)
        for d in range(3):
            n=2*k-d
            entry=a[j+d+1]
            check(entry[:2]==['width',str(n)] and len(entry)==4*n+2,name,n)
            check(list(map(int,entry[2::4]))==want[n][1:],name,n,'coverage')
        end=a[j+4]
        check(end[:2]==['end',str(i)],name,'missing end')
        result.append((i,digest,a[j+1:j+4],end[4:]))
    return result,matches

def run(last):
    total=0
    full_entries=0
    for k in (3,5,7,9,11):
        info=rows(f'separator-read{k}.txt')[0]
        rep=len(middles(k))
        q=(5*rep-2*(1<<((k-1)//2)))<<(k-1)
        check(int(info[3])==rep and int(info[7])==int(info[-1])==q,k)
        total+=q
    for k in [3,5,7,9,11]+([19] if last>=19 else []):
        done=set()
        for row in rows(f'separator-read{k}.txt'):
            if len(row)!=9 or not row[0].isdigit() or row[1]!=row[0]:continue
            n=int(row[0])
            check(row[2]=='1' and evaluate(n,k)==int(row[3]),n,'full alphabet K')
            if n<2*k:check(evaluate(n,k-1)==int(row[4]),n,'full alphabet K-1')
            check(evaluate(n,(n+1)//2)*evaluate(n,n//2)==int(row[5]),n,'full product')
            full_entries+=1+(n<2*k)
            done.add(n)
        check(done=={2*k,2*k-1,2*k-2},k,'missing full terms')
    print('Entries in the full reference comparisons',total)
    print('Full interval single-factor checks in complete runs',full_entries)
    def compared(k):
        n=int(rows(f'separator-coverage{k}.txt')[0][-1])
        test=rows(f'separator-comparison{k}.txt')
        check(int(test[0][-1])==n and test[-1]==['Every','common','residue','modulo','2^64','agrees.'],k)
        print('Common low words in comparison log',k-1,n)
    compared(11)
    original=rows('separator11.txt')
    saved=rows('separator11-cross.txt')
    check(len(original)==len(saved),'cached run length')
    for j in range(1,len(original)-1,5):
        check(original[j][1:5]==saved[j][1:5] and original[j][-1]==saved[j][-1]
              and original[j+1:j+4]==saved[j+1:j+4],'cache',j)
    print('All smaller cached blocks match their uncached digests and totals.')
    ids=[0,1,87381,131071,159743,262143]
    result,num=trial('separator19-dense.txt',19,64,ids)
    full=result[0][2][0][-4:]
    s,x,y,z=map(int,full)
    check(s==1 and x*x==z and x==evaluate(38,19) and y==0,full)
    print('Dense pilot matches',num,'Q19(full)',x)
    a,n=trial('separator19-test0.txt',19,6)
    b,m=trial('separator19-test1.txt',19,6)
    check(a==b and n==m and [row[0] for row in a]==[1537,1538],'devices')
    print('Matching test blocks on both devices',len(a),'reference checks per device',n)
    if last>=19:
        compared(19)
        row=rows('separator-read19.txt')[0]
        check(int(row[7])*6==int(row[-1])*(1<<18),'reference test coverage')
        print('Every middle covered by the logged reference sample sizes.')
    print('All score-cut log tests passed.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--last',type=int,default=11,choices=(11,19))
    run(p.parse_args().last)
