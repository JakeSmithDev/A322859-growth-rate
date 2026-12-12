import numpy as np, math
rng=np.random.default_rng(1)
# 1. g0 profile: marginals, range, T_{1,1}g0 formula, slack
g0=lambda x,y: 1-0.5*(2*x-1)*(2*y-1)
xg,wg=np.polynomial.legendre.leggauss(40)
def gl(f,a,b):
    x=(b-a)/2*xg+(b+a)/2; return (b-a)/2*np.sum(wg*f(x))
print('g0 marginal max dev:', max(abs(gl(lambda y: g0(x,y),0,1)-1) for x in np.linspace(0,1,11)))
err=0;mx=0
for s in np.linspace(-1,1,401):
    lo,hi=max(0,-s),min(1,1-s)
    T=gl(lambda x: g0(x,x+s),lo,hi) if hi>lo else 0
    f=5/6-abs(s)/2-abs(s)**3/3
    err=max(err,abs(T-f)); mx=max(mx,T)
print('T11 g0 vs 5/6-|s|/2-|s|^3/3: max err %.1e, max T g0 = %.6f (slack %.6f)'%(err,mx,1-mx))
# 2. partition of unity of the kernel of uU-vW (U,W uniform), Monte Carlo histogram on integer translates
for (u,v) in [(1,1),(2,1),(3,2),(1,3),(5,3)]:
    N=2_000_000
    z=u*rng.random(N)-v*rng.random(N)
    # sum_k K(z0-k) = density of z mod 1 (times 1) -> should be uniform on [0,1)
    hist,_=np.histogram(np.mod(z,1),bins=20,range=(0,1),density=True)
    print('(u,v)=(%d,%d): density of (uU-vW) mod 1 in [%.4f, %.4f] (should be 1)'%(u,v,hist.min(),hist.max()))
# 3. uniform profile value Phi_{u,v}(1) > -1
def Phi1(u,v):
    def K(s):
        lo,hi=max(0,-s/v),min(1,(u-s)/v); return max(hi-lo,0)/u
    s=np.linspace(-v,u,200001); h=1-np.array([K(si) for si in s])
    ph=np.where(h>0,h*np.log(np.where(h>0,h,1)),0)
    return -1-np.trapezoid(ph,s)
for uv in [(1,1),(2,1),(3,2)]: print('Phi_{%d,%d}(1) = %.6f'%(uv+(Phi1(*uv),)))
