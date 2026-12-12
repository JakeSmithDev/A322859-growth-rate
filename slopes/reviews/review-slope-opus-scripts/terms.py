from fractions import Fraction
from math import factorial, log, exp, sqrt
a=[1,1,1,3,7,23,83,405,2113,12657,82297,596483,4698655,40071743,367854835,3622508685,38027715185,424060091065,5006620130753,62395131973755,818456924866815,11271715349614463,162620408199641115]
P=[Fraction(x,factorial(n)) for n,x in enumerate(a)]
rho=0.655453185868347
for n in range(2,len(a)):
    r1=float(P[n]/P[n-1]); r2=sqrt(float(P[n]/P[n-2]))
    print(n, 'P_n/P_{n-1}=%.6f'%r1, 'sqrt(P_n/P_{n-2})=%.6f'%r2, 'P_n^(1/n)=%.5f'%(float(P[n])**(1/n)), 'P_n/rho^n=%.5f'%(float(P[n])/rho**n))
