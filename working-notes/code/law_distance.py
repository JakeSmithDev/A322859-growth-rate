"""Total variation from the certified projection. Python standard library.

All sums use integers and exact fractions. See Sections 38.18-20 for the
derivation, the arithmetic error allowances and the frequency tail bound.
"""
from fractions import Fraction as F
from math import factorial,isqrt,prod
from pathlib import Path
import json
from certify import decimal,show

DATA=Path(__file__).resolve().parents[1]/'data'
UNIT=1<<144
V=UNIT
J=5400
K=24
H=36
S=1<<60
def odd(x,alternating):
    assert 2*abs(x)<=V
    d=x*x//V
    if alternating:d=-d
    y=x
    r=0
    for k in range(1,122,2):
        r+=y//k
        y=y*d//V
    return r

PI=16*odd(V//5,True)-4*odd(V//239,True)
LOG2=2*odd(V//3,False)
assert 31415926*V<10**7*PI<31415927*V

def logfrac(a,b):
    assert a>=b>0
    d=a.bit_length()-b.bit_length()
    if a<(b<<d):d-=1
    assert 0<=d<=24
    b<<=d
    return LOG2*d+2*odd(V*(a-b)//(a+b),False)

def argument(y,x):
    assert y>=0 and x>0
    if y>x:return PI//2-argument(x,y)
    if 2*y>x:
        return PI//4+odd(V*(y-x)//(y+x),True)
    return odd(V*y//x,True)

def expval(x):
    assert -128*V<=x<=4*V
    u=x//256
    total=cur=V
    for j in range(1,41):
        cur=cur*u//(V*j)
        total+=cur
    for j in range(8):total=total*total//V
    return total

def trig(x):
    assert abs(x)<=2000*V
    y=(x+PI)%(2*PI)-PI
    assert abs(y)<4*V
    co=cur=V
    si=0
    for j in range(1,81):
        cur=cur*y//(V*j)
        if j%4==1:si+=cur
        if j%4==2:co-=cur
        if j%4==3:si-=cur
        if j%4==0:co+=cur
    return co,si

def present(tag,center,rad,digits=19):
    show(tag,(center-rad,center+rad),digits)

def output_exp(tag,center,rad):
    assert abs(center)<1 and rad<F(1,1000)
    y=F(expval((center.numerator*V)//center.denominator),V)
    present(tag,y,3*rad+F(1,10**28),17)

def limits(tab,tr,q,d3):
    # The missing Taylor polynomial begins at order 3 in each comparison.
    r1=sum(F(x,S) for x in tab)
    r2=sum(F(x*x,S*S) for x in tab)
    dl=tr-r1
    dq=q-r2
    l1=F(sum(logfrac(S+x,S) for x in tab),V)
    l2=F(sum(logfrac(S+2*x,S) for x in tab),V)
    mu=F(sum(V*x//(S+x) for x in tab),V)
    a=(l1+dl-dq/2)/2
    tmu=mu+dl-dq
    log2m=l1-l2/2+dq/2
    err=F(1,10**16)
    ea=d3/6+err
    em=d3+err
    # log E R^2 has remainder bounded by the s=2 version of (324z).
    e2=F(4,3)*d3+err
    present('log B0',a,ea)
    present('sum mu',tmu,em)
    output_exp('B0',a,ea)
    output_exp('E R^2',log2m,e2)
    present('KL valid to uniform',a-tmu/2,ea+em/2)
    present('KL uniform to valid',tr/2-a,ea+err)
    present('Var(X+U)',q/8,F(1,8*10**17))
    row,=[r for r in (DATA/'fredholm-deep.txt').read_text(encoding='ascii').splitlines() if r.startswith('C [')]
    c1,c2=map(F,row.split('[')[1].split(']')[0].split(', '))
    logc=F(logfrac(c1.numerator,c1.denominator),V)
    h=(logc+a)/2
    eh=(c2-c1+ea)/2+err
    output_exp('C0',h,eh)
    present('E X',h-tr/4,eh+err)
    present('Ev X',h-tmu/4,eh+em/4)
    return int(l1*V),dq

def upper_sqrt(x):
    return F(1+isqrt((x.numerator<<(2*192))//x.denominator),1<<192)

def main():
    trial=json.loads((DATA/'law.json').read_text(encoding='ascii'))
    certificate=json.loads((DATA/'law.bounds.json').read_text(encoding='ascii'))
    assert trial['scale']==S and trial['M']==64 and trial['degree']==3
    tab=sorted(trial['sign1']+trial['sign-1'],reverse=True)
    assert len(tab)==1024 and all(type(x) is int and 0<=2*x<=S for x in tab)
    tr,q,cube=[F(certificate['trace'+str(j)]) for j in (1,2,3)]
    D3=F(certificate['defect3'])
    assert 0<D3<=F('1.6e-14')
    assert F(certificate['epsilon'])<=F('5e-15')
    l1,dq=limits(tab,tr,q,D3)
    assert 0<dq<F('2.1e-10')
    short=[z for z in tab if (z<<14)>S]
    small=[z for z in tab if (z<<14)<=S]
    print('denominator',V,'large factors',len(short),'small factors',len(small))
    print('frequencies',J,'cutoff',F(J,3),'moments through',H)
    assert len(short)<150
    # s=(9+i*j)/3. Re log(1+s*x) and its argument are accumulated
    # separately. For small x sum the polynomial in s by exact moments.
    sums=[(sum(x**k for x in small)*(-1)**(k-1),k*(3*S)**k) for k in range(1,H+1)]
    c=[(3*S+9*x,x) for x in short]
    den=(3*S)**2
    real_total=mod_total=weighted=0
    for j in range(J+1):
        r=i=0
        for z,x in c:
            w=j*x
            r+=logfrac(z*z+w*w,den)
            i+=argument(w,z)
        a,b=1,0
        for p,m in sums:
            a,b=9*a-j*b,j*a+9*b
            r+=2*((V*a*p)//m)
            i+=(V*b*p)//m
        # s(s-1)=(g+i*h)/9
        g=54-j*j
        h=15*j
        lr=(6*l1-r)//4+g*V*dq.numerator//(36*dq.denominator)
        li=(j*l1-3*i)//6+h*V*dq.numerator//(36*dq.denominator)
        amplitude=expval(lr)
        co,si=trig(li)
        mul=1+(j!=0)
        real_total+=mul*(9*amplitude*(co*g+si*h)//(V*(g*g+h*h)))
        # 2+3|s| <= 11+j.
        mod_total+=mul*amplitude
        weighted+=mul*amplitude*(11+j)
        if j in (0,3,30,90,300,900,1800,2700,3600,4500,J):
            print('through',j,'partial',decimal(F(real_total,6*PI),20),
                   'modulus',decimal(F(amplitude,V),22),flush=True)
    anchor=F(real_total,6*PI)
    # Summed fixed-point calculation error, including pi in normalization.
    arithmetic=F(1,10**18)
    bound2=F(1,10**17)
    maxlog=1801**2*(bound2/4+(11+J)*D3/12)
    assert maxlog<F(1,100)
    prop=(F(mod_total,V)*bound2/4+F(weighted,V)*D3/12)*F(100,99)/18
    # Eigenvalue lower bounds via the whole compressed matrix, not its
    # diagonal alone. A weaker 10^-6 error suffices for this tail estimate.
    lower=[F(x,S)-F(1,10**6) for x in tab[:K]]
    assert min(lower)>0
    assert K%2==0
    tail=upper_sqrt(prod(1/x+3 for x in lower))*2*F(8,5)**2*3**(2+K//2)/(18*(1+K//2)*J**(1+K//2))
    # At period 6*pi the aliases sum to at most 1/(exp(12*pi)-1).
    alias=F(1,1)/(sum(F(36**j,factorial(j)) for j in range(121))-1)
    for name,x in [('max log',maxlog),('arithmetic',arithmetic),('projection',prop),
                   ('tail',tail),('alias',alias)]:
        print(name,'<=',decimal(x,24,True))
    err=arithmetic+prop+tail
    show('total variation',(anchor-err-alias,anchor+err),18)
    assert err+alias<F(1,10**12)
    print('All frequency and error checks passed.')

if __name__=='__main__':main()
