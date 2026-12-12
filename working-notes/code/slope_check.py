"""Compare exact integer counts with the residue terms in (103).
Uses only data/slope-counts.txt and the rounded output of code/slopes.py.
The finite C_720 is just a numerical estimate of the limiting constant.
"""
from pathlib import Path
import math

def b(n,q):
    j=n%q
    return j*(q-j)/(2*q*q)

def main():
    where=Path(__file__).resolve().parents[1]/'data'
    profiles={}
    for row in (where/'slopes.txt').read_text(encoding='utf8').splitlines():
        x=row.split()
        if not x:continue
        if x[0]=='slope':
            key=tuple(map(int,x[1:]))
        if x[:2]==['16','56']:
            V,_,Dx,Dy=map(float,x[2:])
        if x[0]=='720' and len(x)==3:
            profiles[key]=(V,float(x[2]),Dx,Dy)
    table={}
    for row in (where/'slope-counts.txt').read_text(encoding='ascii').splitlines():
        u,v,n,m=map(int,row.split())
        table.setdefault((u,v),{})[n]=m
    for (u,v),counts in table.items():
        V,C,Dx,Dy=profiles[u,v]
        m=max(counts)
        print('slope',u,v,'V',V,'C720',C,'Dx',Dx,'Dy',Dy)
        print('n scaled_probability n_log_scaled_over_C720 after_residue_removal')
        vals={}
        for n in range(6,m+1):
            z=math.log(counts[n]/math.factorial(n))-n*V
            y=n*(z-math.log(C))
            adjusted=y+Dx*b(n,u)+Dy*b(n,v)
            vals[n]=(y,adjusted)
            print('%2d %.10f %+.10f %+.10f'%(n,math.exp(z),y,adjusted))
        for r in [12,6]:
            spreads=[]
            for j in range(2):
                yy=[vals[n][j] for n in range(m-r+1,m+1)]
                spreads.append(max(yy)-min(yy))
            print('last %d raw spread %.9f adjusted spread %.9f'%(r,*spreads))
if __name__=='__main__':main()
