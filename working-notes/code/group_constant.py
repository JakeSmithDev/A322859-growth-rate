"""Leading factor for validity on just one parity, Section 37.10."""
from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction as F
from math import factorial
from certify import (decimal,show,exponential,product,rev,integral,interval,require)
from fredholm import (Trial,scale,plus,coordinate,sample,affine,reflect,
                      component,sqrt_interval)
from group_check import verify

class Rectangle(Trial):
    def rectangle(self,i,j,mirror,above):
        left,right=i[0],j[0]
        # 8*S^3 times one half of each direct or reflected kernel.
        forms={left:coordinate(i,True,False),right:coordinate(j,False,mirror)}
        gauge={(0,0):self.base**3}
        if left==right:
            return {} if left=='S' else gauge
        if 'D' in forms:
            if 'R' in forms:return gauge
            if 'S' in forms:return {}
            y=forms['C']
            if sample(y,above)>8:y=reflect(y,4)
            return plus(scale(self.at('B',y),4*self.base**2),gauge,-1)
        if 'S' not in forms:
            x,y=forms['R'],forms['C']
            return plus(scale(self.g(x,y,affine(y,x,-1),above),4),gauge,-1)
        s=forms['S']
        if 'R' in forms:
            x=forms['R']
            return scale(self.g(x,affine(s,x),s,above),4)
        y=forms['C']
        return scale(self.g(affine(y,s,-1),y,s,above),4)

    def kernel(self,odd,sign):
        require(not odd,'no split by residue')
        types=[('R',0),('D',0),('C',0),('C',1)]+[('S',q) for q in (-1,0,1)]
        mats=[]
        for above in (True,False):
            D={}
            for i,a in enumerate(types):
                for j,b in enumerate(types):
                    v=plus(self.rectangle(a,b,False,above),
                           self.rectangle(a,b,True,above),sign)
                    D[i,j]=v
                    require(all(p<=self.m and q<=self.m for p,q in v),'degree')
            mats.append(D)
        U,L=mats
        for (i,j),v in U.items():
            require(v=={(b,a):x for (a,b),x in L[j,i].items()},'symmetry')
            if i==j:require(all(x==(0,0) for x in v),'diagonal variation')
        return len(types),U,{k:plus(L[k],U[k],-1) for k in U}

    def rectangle_norm(self):
        S=self.base
        a,b,l,m=[[int(t*S) for t in self.q[name]] for name in 'ABLM']
        a,b,l,m=[product(p,p) for p in (a,b,l,m)]
        # [p,q]^* as in Section 6.6 using the squared polynomials.
        F0=factorial(2*self.m+1)
        def corrstar(p,q):
            x=product([u*factorial(i) for i,u in enumerate(p)],
                      [u*factorial(i) for i,u in enumerate(rev(q))])
            return [0]+[z*(F0//factorial(i+1)) for i,z in enumerate(x)]
        # The two halves of the middle score integral agree by symmetry.
        real=2*(integral(product(l,corrstar(b,a)))+integral(product(m,corrstar(a,b))))/(S**6*F0)
        dummy=2*integral(b)/S**2
        return real,dummy

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--trial',type=Path,default=Path('data/group-small.json'))
    p.add_argument('--degree',type=int,default=134)
    p.add_argument('--precision',type=int,default=80)
    p.add_argument('--probe',action='store_true')
    o=p.parse_args()
    verify(o.trial,1,28,max_eps=F(1,10**24))
    t=Rectangle(o.trial)
    for name in ['L','M']:
        lo,hi=interval(t.q[name],96)
        require(lo>F(53,100),'score slack')
        print(name,'lower Bernstein bound',decimal(lo,15))
    real,dummy=t.rectangle_norm()
    m=real+dummy
    show('real',(real,real),24)
    show('dummy',(dummy,dummy),24)
    require(F(1)<m<F(102,100),'squared norm')
    dl=dh=F(1)
    for sign in (1,-1):
        v=component(t,False,sign,o.degree,o.precision,o.probe,True)
        if not o.probe:
            dl*=F(decimal(v,44))
            dh*=F(decimal(v,44,True))
    if o.probe:return
    show('product of small determinants',(dl,dh),27)
    dl,dh=sqrt_interval(2/dh,2/dl,41)
    error=F(1,10**17)
    # Only the real cells have a centered score variable. The term
    # with the total norm would incorrectly include the dummy block.
    print('Discarded total-norm expression, lower endpoint',
          decimal(dl*exponential(-m/2-error)[0],17))
    rl,rh=dl*exponential(-real/2-error)[0],dh*exponential(-real/2+error)[1]
    show('one-parity constant',(rl,rh),24)
    require(round(rl,15)==round(rh,15),'rounding')
    print('Rounded to 15 places',decimal(round(rl,15),15))
    print('All one-parity determinant checks passed.')

if __name__=='__main__':main()
