"""Certified evaluation for primitive slopes by rational continuation.

Input is a list of u,v pairs. Use --digits for the desired width in
decimal places. The search has no hard-coded degree or numerical seed.
Generation uses python-flint. The stored trials can be checked separately
with standard-library Python by series_check.py.
"""
from fractions import Fraction as Q
from math import gcd
import argparse
import json
from pathlib import Path
import sys
from series import coefficients,trial
from series_check import check

def search(u,v,places):
    target=Q(1,10**places)
    n=4
    while True:
        print('order',n,'for',u,v,flush=True)
        data=coefficients(u,v,n)
        K=1
        while K<=n:
            t,_=trial(u,v,n,K,data)
            try:
                lo,hi=check(t,quiet=True)
            except ArithmeticError as e:
                print('K',K,'trial rejected by',e,flush=True)
            else:
                if hi-lo<=target:
                    check(t,places+4)
                    return t
                print('K',K,'interval too wide',flush=True)
            if n<4*places:break
            K*=2
        n*=2

def main():
    p=argparse.ArgumentParser()
    p.add_argument('pairs',nargs='+')
    p.add_argument('--digits',type=int,default=10)
    p.add_argument('--save',type=Path)
    o=p.parse_args()
    if o.digits<1:p.error('digits must be positive')
    out=[]
    for pair in o.pairs:
        u,v=map(int,pair.split(','))
        if not u>=v>=1 or gcd(u,v)!=1:p.error('provide positive primitive pairs u>=v')
        out.append(search(u,v,o.digits))
    if o.save:
        # Large integer coefficients have no intrinsic size cap.
        if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
        o.save.write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='ascii')
if __name__=='__main__':main()
