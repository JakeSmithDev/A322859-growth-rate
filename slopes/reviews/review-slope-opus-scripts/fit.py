import numpy as np, math
from math import factorial, log
a=[1,1,1,3,7,23,83,405,2113,12657,82297,596483,4698655,40071743,367854835,3622508685,38027715185,424060091065,5006620130753,62395131973755,818456924866815,11271715349614463,162620408199641115]
lP=np.array([log(a[n])-math.lgamma(n+1) for n in range(len(a))])
Vc=-0.42242839576832133826
for lo in (10,12,14):
  for K in (1,2,3):
    ns=np.arange(lo,23)
    # model: log P_n = nV + c + sum_{k=1..K} d_k/n^k
    M=np.column_stack([ns,np.ones_like(ns,dtype=float)]+[1.0/ns**k for k in range(1,K+1)])
    sol,*_=np.linalg.lstsq(M,lP[ns],rcond=None)
    print('n>=%d, %d inverse powers: V=%.6f exp(V)=%.6f'%(lo,K,sol[0],math.exp(sol[0])))
# with V fixed at the certified value: residual of fit vs free fit
for lo in (12,14):
  ns=np.arange(lo,23)
  y=lP[ns]-ns*Vc
  M=np.column_stack([np.ones_like(ns,dtype=float),1.0/ns,1.0/ns**2])
  sol,res,*_=np.linalg.lstsq(M,y,rcond=None)
  print('V fixed, n>=%d: C=exp(c)=%.4f d1=%.3f d2=%.3f max|resid|=%.2e'%(lo,math.exp(sol[0]),sol[1],sol[2],np.abs(M@sol-y).max()))
