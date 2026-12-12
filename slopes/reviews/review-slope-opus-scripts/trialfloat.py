import json, numpy as np, math, sys
from numpy.polynomial import chebyshev as Ch
rows=json.load(open(sys.argv[1],encoding='ascii'))
t=[r for r in rows if (r['u'],r['v'])==(1,1)][0]
den=t['den']
f=lambda c: (lambda x: Ch.chebval(2*np.asarray(x)-1,[ci/den for ci in c]))
A=f(t['A'][0]); B=f(t['B'][0]); Hm=f(t['H'][0]); H0=f(t['H'][1])
H=lambda s: np.where(s<0, Hm(np.asarray(s)+1), H0(s))
xg,wg=np.polynomial.legendre.leggauss(200)
def gl(fn,a,b):
    x=(b-a)/2*xg+(b+a)/2; return (b-a)/2*np.sum(wg*fn(x))
# int G over board, split y at y=x
mass=gl(lambda x: np.array([gl(lambda y: A(xx)*B(y)*H(y-xx),0,xx)+gl(lambda y: A(xx)*B(y)*H(y-xx),xx,1) for xx in x]),0,1)
D=-1-gl(lambda x: np.log(A(x)),0,1)-gl(lambda y: np.log(B(y)),0,1)-gl(lambda s: np.log(Hm(s+1)),-1,0)-gl(lambda s: np.log(H0(s)),0,1)+mass+gl(lambda s: Hm(s+1),-1,0)+gl(H0,0,1)-2
w=1/(A(1.0)*B(1.0))
print('mass=%.16f  D=%.16f  log w=%.16f  diff=%.1e'%(mass,D,math.log(w),D-math.log(w)))
ss=np.linspace(-1,1,20001); print('true min H on grid = %.6f at s=%.4f'%(H(ss).min(), ss[H(ss).argmin()]))
xs=np.linspace(0,1,10001); print('min A=%.6f min B=%.6f'%(A(xs).min(),B(xs).min()))
# primal value at the board density g=G (marginals equal 1 up to ~1e-30)
def Tg(s):
    lo,hi=max(0,-s),min(1,1-s); return gl(lambda x: A(x)*B(x+s)*H(np.full_like(x,s)),lo,hi) if hi>lo else 0.0
def ent_row(xx):
    return gl(lambda y: (lambda g: g*np.log(g))(A(xx)*B(y)*H(y-xx)),0,xx)+gl(lambda y: (lambda g: g*np.log(g))(A(xx)*B(y)*H(y-xx)),xx,1)
ent=gl(lambda x: np.array([ent_row(xx) for xx in x]),0,1)
vac=gl(lambda s: np.array([(lambda h: h*math.log(h))(1-Tg(si)) for si in s]),-1,0)+gl(lambda s: np.array([(lambda h: h*math.log(h))(1-Tg(si)) for si in s]),0,1)
print('primal Phi(G)=%.16f'%(-ent-1-vac))
