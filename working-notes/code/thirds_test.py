"""Check the six-cell weights with uniform inputs and exact counts.

Sum directly on integer rows and count the possible column translations.
Fit a polynomial of degree at most four on each class mod 12. The last two
values on each class are held out. Use only standard-library Python.
"""
from fractions import Fraction as F
from itertools import product
from math import prod

def raw(n,a,b):
    # For a hexagon set its three external row arguments, solve for the
    # middle argument and column offsets, then count legal translations.
    H=H2=V=W=0
    for x,y,z in product(range(n),repeat=3):
        h,r=divmod(x+y+z,3)
        if r or (a*(h-x))%b or (a*(h-y))%b:continue
        c=(0,a*(h-x)//b,a*(z-h)//b)
        w=max(0,n-max(c)+min(c))
        H+=w
        if x==y:H2+=w
    for x,z in product(range(n),repeat=2):
        h,r=divmod(z-x,3)
        if r or (a*h)%b:continue
        t=a*h//b
        V+=max(0,n-abs(t))
        W+=max(0,n-abs(2*t))
    return H,H2,V,W

def interpolate(data):
    def weight(i):
        den=prod(i-j for j in data if i!=j)
        return F(1,den)
    def value(x):
        return sum(weight(i)*prod(x-j for j in data if i!=j)*v for i,v in data.items())
    def linear():
        return sum(weight(i)*sum(prod(-j for j in data if j!=k and j!=i)
                                 for k in data if k!=i)*v for i,v in data.items())
    return value,linear()

def main():
    co=(2,-1,-1)
    si=(0,1,-1)
    for a,b in [(1,2),(2,1)]:
        print('X step',a,'Y step',b)
        print('n H H2 V W')
        rows={n:raw(n,a,b) for n in range(1,85)}
        for n,v in rows.items():print(n,*v)
        print('n mod 12, four linear coefficients, weighted sum')
        sums=[]
        for i in range(1,13):
            terms=[]
            for k in range(4):
                value,linear=interpolate({n:rows[n][k] for n in range(i,i+60,12)})
                if any(value(n)!=rows[n][k] for n in (i+60,i+72)):
                    raise ArithmeticError(('interpolation failed',i,k))
                terms.append(linear)
            s=F(2,3)*terms[0]-2*sum(terms[1:])
            sums.append(s)
            print(i%12,*terms,s)
        u=max(0,1-F(2*a,3*b))
        v=max(0,1-F(a,3*b))
        print('residue, linear term after removing period four, formula')
        for i,s in enumerate(sums):
            response=s-sum(sums[i%4::4])/3
            model=F(0)
            for r in range(b):
                w=len(range(r,i+1,b))%3
                model+=F(4,9)*((2*u+v)*co[w]+u*si[w])
            if response!=model:raise ArithmeticError((i+1,response,model))
            print((i+1)%12,response,model)
    print('All 192 held-out counts and 24 coefficients agree.')

if __name__=='__main__':
    main()
