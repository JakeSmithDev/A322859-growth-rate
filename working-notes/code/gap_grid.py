"""Independent discretization for the summand gap. Requires NumPy.

No inverse trial or triangle decomposition is used here. This is a
floating-point convergence test, not the enclosure in runner_up.py.
"""
import json
from pathlib import Path
import numpy as np
from numpy.polynomial.chebyshev import chebval

data=json.loads(Path('data/edge.json').read_bytes())
def val(key,t):
    return chebval(2*t-1,[q/data['den'] for q in data[key][:35]])

def H(s):
    u=np.minimum(s,1-s)
    return np.where(u<0,val('L',np.clip(u+1,0,1)),val('M',np.clip(s,0,1)))

def grid(n):
    x=(np.arange(n)+.5)/n
    s=(np.arange(3*n)+.5)/n-1
    y=np.clip((s[None,:]+x[:,None])/2,0,1)
    A=val('A',x)
    B=val('B',2*np.minimum(y,1-y))
    T=.5*A[:,None]*B*H(s)[None,:]*((y>0)&(y<1))
    row=np.arange(n)
    # On both slanted edges use half the interior density.
    T[row,n-1-row]=.25*A*val('B',0)*H(-x)
    T[row,3*n-1-row]=.25*A*val('B',0)*H(2-x)
    K=T@T.T/n
    W=np.linalg.solve(np.eye(n)-K/n,K)
    R=W@T/n
    t=np.arange(2*n+1)/(2*n)
    score=np.arange(2*n+1)[:,None]+n-row-1
    Y=val('B',2*np.minimum(t,1-t))
    g=A*Y[:,None]*H(s[score])
    D=2*(R[row,score]*g).mean(axis=1)
    assert max(abs(D-D[::-1]))<1e-10
    assert np.all(np.diff(D[:n+1])>0)
    return D

print('n 2D(0) 2D(1/4) 2D(1/2) first difference divided by mesh, for D')
for n in (40,80,160,320,640):
    v=grid(n)
    print(n,*(f'{2*x:.12f}' for x in v[[0,n//2,n]]),f'{2*n*(v[1]-v[0]):.9f}')
