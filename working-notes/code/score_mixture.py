"""Exploratory angle-moment scan in Sections 40 and D.6. NumPy only.
The exponential bound in Section 40 is proved analytically.
"""
import numpy as np
import math

def sample(R,lo,hi,count,last):
    r=np.linspace(lo,hi,count)[:,None]
    z=np.cos(np.linspace(0,math.pi,721)[None,:])
    x=r*z
    eta=f=0
    print('R k max_log_mgf_over_r2 r cosine minimum_relative_density')
    for k in range(last+1):
        J=sum((r*R/2)**(2*j+k)/(math.factorial(j)*math.factorial(j+k)) for j in range(20))
        F=(2*R**-k if k else 1)*np.cos(k*np.arccos(z))
        eta=eta+F*J
        f=f+F
        if k==0 or (k==1 and R!=2.):continue
        q=(np.log(eta)-x)/r**2
        i,j=np.unravel_index(q.argmax(),q.shape)
        print(R,k,*('%.12f'%v for v in (q[i,j],r[i,0],z[0,j],f.min())))

if __name__=='__main__':
    sample(2.,.001,3.3,180,24)
    for R in [1.8,1.75,1.72,1.67]:sample(R,.005,3.3,180,9)
