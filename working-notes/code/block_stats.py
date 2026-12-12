"""Exhaustive statistics of the two parity blocks from existing cut tables."""
import argparse
import concurrent.futures as cf
import ctypes as ct
from itertools import combinations,permutations
import json
import math
from pathlib import Path
import time
import sys
import numpy as np
from numpy.polynomial.chebyshev import chebval
from combine_fast import Lookup,Side,U,P,library,verify

V=-0.242466474121626914440942909243204089252
DATA=Path(__file__).resolve().parents[1]/'data'
C=ct.c_double

def extent(k,lib,a,threads,perms):
    n=2*k
    # One mask of each complementary pair. Bits and prefix sums split at L.
    L=min(k,18)
    m=1<<(n-L)
    low=np.arange(1,1<<L,2,dtype=np.uint32)
    pop=np.bitwise_count(low)
    low=low[pop.argsort(kind='stable')]
    start=np.r_[0,np.bincount(pop,minlength=L+1).cumsum()].astype(np.uint32)
    raw=json.loads((DATA/'edge.json').read_text(encoding='ascii'))
    y=(0.5+np.arange(n))/n
    b=np.ascontiguousarray(np.log(chebval(4*np.minimum(y,1-y)-1,
                                           [z/raw['den'] for z in raw['B']])))
    dl=2*((low[:,None]>>np.arange(L,dtype=np.uint32))&1).astype(np.float64)-1
    left_u=(dl*(b[:L]/2)).sum(axis=1)
    left_w=(dl.cumsum(axis=1)**2).sum(axis=1)
    io=np.zeros((m,14),np.uint64)
    obs=np.zeros((m,21))
    step=max(1,m//(24*threads))
    N=math.comb(n,k)
    assert k<=18 and (1<<L)*2*math.factorial(k)**2<1<<128
    def work(h):
        ret=lib.subset_stats(ct.byref(a),n,L,h,min(m,h+step),low.ctypes.data,
                 start.ctypes.data,b.ctypes.data,left_u.ctypes.data,left_w.ctypes.data,
                 perms/N,math.log(math.factorial(k))+k*V,io.ctypes.data,obs.ctypes.data)
        assert ret==0,ret
    with cf.ThreadPoolExecutor(max_workers=threads) as pool:
        list(pool.map(work,range(0,m,step)))
    def pair(j):
        return sum(map(int,io[:,j]))+(sum(map(int,io[:,j+1]))<<64)
    def record(j,s):
        nonempty=io[:,12]>0
        high=int(s(io[nonempty,j+1]))
        sel=np.flatnonzero(nonempty & (io[:,j+1]==high))
        lo=int(s(io[sel,j]))
        sel=sel[io[sel,j]==lo]
        mask=int(io[sel,10+(j-6)//2].min())
        return lo+(high<<64),mask
    prod,total,squares=2*pair(0),pair(2),pair(4)
    top,bot=record(6,np.max),record(8,np.min)
    assert 2*sum(map(int,io[:,12]))==N and prod==perms
    if k<=5:
        def count(s):
            return sum(len(set(b-i for i,b in enumerate(z)))==k for z in permutations(s))
        tab={sum(1<<j for j in S):count(S) for S in combinations(range(n),k)}
        pairs={mask:x*tab[((1<<n)-1)^mask] for mask,x in tab.items() if mask&1}
        assert (total,squares)==(sum(tab.values()),sum(x*x for x in tab.values()))
        for record_value,f in [(top,max),(bot,min)]:
            v=f(pairs.values())
            assert record_value==(v,min(mask for mask in pairs if pairs[mask]==v))
    for val,mask in (top,bot):
        lookup=lambda m:lib.check_one(ct.byref(a),m)
        assert lookup(mask)*lookup(mask^((1<<n)-1))==val
    z=np.array([math.fsum(col) for col in obs.T])/(N//2)
    np.testing.assert_allclose(z[[0,5,9,11]],
        [1,k*k/(n-1)*b.var(),(n+1)/(3*k),1],atol=1e-10,rtol=1e-10)
    np.testing.assert_allclose(z[[7,20]],
        [z[2]+z[5]+2*z[6],(z[2]-z[8])/2],atol=1e-10,rtol=1e-10)
    var=z[2]-z[1]**2
    cv=z[8]-z[1]**2
    skew=(z[3]-3*z[2]*z[1]+2*z[1]**3)/var**1.5
    kurt=(z[4]-4*z[3]*z[1]+6*z[2]*z[1]**2-3*z[1]**4)/var**2
    print('k',k,'N',N,'sum_xy',prod,'sum_x',total,'sum_x_squared',squares)
    print('max_xy',*top,'min_xy',*bot)
    print('statistics',' '.join(f'{v:.11f}' for v in [
        z[1],var/k,z[5]/k,(z[7]-z[1]**2)/k,cv/var,z[6]/math.sqrt(var*z[5]),
        skew,kurt,z[9],z[12],z[13]/k,(z[18]-z[17]**2)/k,z[15],z[16],
        z[14],top[0]*N/prod,bot[0]*N/prod]))
    print('raw averages',' '.join(f'{v:.13g}' for v in z),flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True,help='cut table directory')
    p.add_argument('--threads',type=int,default=12)
    p.add_argument('--first',type=int,default=4)
    p.add_argument('--last',type=int,default=18)
    args=p.parse_args()
    assert 4<=args.first<=args.last<=18 and args.threads>=1
    perms=dict(tuple(map(int,line.split())) for line in (DATA/'counts.txt').read_text().splitlines())
    lib=library(args.lib)
    lib.subset_stats.argtypes=[ct.POINTER(Side),U,U,U,U,P,P,P,P,P,C,C,P,P]
    print('Each pair uses a mask with bit zero set. Integers following max_xy and min_xy are product and least witness mask.')
    print('statistics E_X Var_X/k Var_U/k Var_(X+U)/k corr_XY corr_XU skew_X kurt_X E_W Ev_W Ev_U2/k Varv_X/k TV KL E_likelihood2 max_likelihood min_likelihood')
    print('Raw columns: mass, X, X2, X3, X4, U2, UX, (X+U)2, XY, W, W2, L, LW, LU2, L2, abs(L-1)/2, LlogL, LX, LX2, LUX, (X-Y)^2/4')
    print('Here X=log(F(S)/k!)-kV, Y uses the complement, L=F(S)F(Sc)N/a(2k), Ev uses relative weight L.')
    for k in range(args.first,args.last+1):
        start=time.perf_counter()
        a=Side(Lookup(args.out,k,2*k+int(k!=18),8 if k==18 else None))
        verify(lib,a)
        extent(k,lib,a,args.threads,perms[2*k])
        del a
        print('k',k,'time',time.perf_counter()-start,file=sys.stderr)
    print('All exact products, masses, analytic averages and cross-checks passed.')

if __name__=='__main__':main()
