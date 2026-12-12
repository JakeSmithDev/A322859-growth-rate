# numeric check of the special profile g0 for (1,1) and of Phi(1), Phi(g0)
import numpy as np
from numpy.polynomial.legendre import leggauss
xi,om=leggauss(60); xi=(xi+1)/2; om=om/2
g0=lambda x,y:1-0.5*(2*x-1)*(2*y-1)
T=lambda s:(1-abs(s))*np.sum(om*g0((1-abs(s))*xi+max(0,-s),(1-abs(s))*xi+max(0,s)))
worst=max(abs(T(s)-(5/6-abs(s)/2-abs(s)**3/3)) for s in np.linspace(-1,1,401))
print('max |T g0(s) - (5/6-|s|/2-|s|^3/3)| on 401 points:',worst)
print('row marginals of g0 at x=0,.3,1:',[float(np.sum(om*g0(x,xi))) for x in (0,.3,1)],' range of g0:',g0(0,1),g0(0,0))
phi=lambda w:np.where(w>0,w*np.log(np.maximum(w,1e-300)),0.0)
X,Y=np.meshgrid(xi,xi); W=np.outer(om,om)
ent=np.sum(W*phi(g0(X,Y)))
vac=2*np.sum(om*phi(1-(5/6-xi/2-xi**3/3)))
print('Phi(g0) = %.6f   (int phi(g0)=%.6f, vacancy integral=%.6f)'%(-ent-1-vac,ent,vac))
print('Phi(1)  = %.6f   (exact -1/2)'%(-1-2*np.sum(om*phi(xi))))
