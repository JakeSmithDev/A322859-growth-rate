"""Compute the finite variance formula for available choices in Section 37.14."""
from pathlib import Path
from group_grid import finite
import json
import argparse
import numpy as np

def rows(k,data):
    A,B,H,P,E,T=finite(k,data,matrices=True)
    grid=[-1,0,k//4,(k-1)//2,k//2,k-1,k]
    G=[]
    Y=[]
    stats=[]
    for i in grid:
        cols=(np.arange(2*k)+k-i)%(3*k)  # reflect the two empty endpoint labels into one
        a=B*H[cols]
        f=1-H[cols]
        v=a.sum()/k
        h=np.r_[np.zeros(k),np.full(k,v),a]
        g=h-E[:,cols]@a
        gy=np.r_[np.zeros(k),np.ones(k),B]-g
        # Independent construction from the two coefficients on real and dummy cells.
        x=np.zeros_like(P)
        x[k:]=H[cols]
        r,c=np.ogrid[:k,:2*k]
        j=c-r+i
        mask=(0<=j)&(j<2*k)
        x[:k][mask]=-a[j[mask]]
        g2=np.r_[(x*P).sum(axis=1),(x*P).sum(axis=0)]
        assert np.max(abs(g-g2))<1e-12
        assert abs(np.sum(g[:2*k])-np.sum(g[2*k:]))<1e-10
        G.append(g)
        Y.append(gy)
        stats.append((v,np.sum(B*(1-B)*H[cols]*f)/k))
    V=np.asarray(G+Y).T.copy()
    sol=np.linalg.solve(T,V)
    err=np.abs(T@sol-V).max()
    assert err<1e-11
    vals=np.sum(V*sol,axis=0)/k
    chi,other=np.split(vals,2)
    out=[]
    for i,(v,floor) in enumerate(stats):
        assert abs(other[i]-(1-2*v+chi[i]))<1e-11
        assert chi[i]+1e-13>=v*v/2 and v-chi[i]>=floor-1e-13
        out.append([v,chi[i],v-chi[i],floor])
    for i,j in ((0,6),(1,5),(3,4)):assert np.max(abs(np.subtract(out[i],out[j])))<1e-11
    return [(grid[i],out[i]) for i in (2,3,6)],err

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--sizes',type=int,nargs='+',default=[8,16,32,64,128,256,512,1024])
    o=p.parse_args()
    data=json.loads(Path('data/group1.json').read_text(encoding='ascii'))
    print('k i v chi variance lower solve_residual')
    for k in o.sizes:
        table,err=rows(k,data)
        for i,row in table:
            print(k,i,*['%.14f'%s for s in row],'%.2e'%err,flush=True)
    print('Each grid passed the checks of g, complementary variances and reflection.')

if __name__=='__main__':main()
