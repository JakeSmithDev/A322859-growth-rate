"""Finite-board counts for all positive directions from maximal step 3.

Run with slope_count.c built as a shared library. For noncoprime pairs the
avoidance rule requires an integer multiple of the specified displacement.
"""
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
import argparse
from pathlib import Path
from slope_count import count

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--last',type=int,default=24)
    parser.add_argument('--threads',type=int,default=8)
    parser.add_argument('--lib',type=Path,required=True)
    o=parser.parse_args()
    assert 8<=o.last<=27 and 1<=o.threads<=32
    lib=ct.CDLL(str(o.lib.resolve()))
    U,P=ct.c_uint32,ct.c_void_p
    for name,params in [('base_table',[U]*4+[P]),('expand_table',[U]*3+[P,P]),
                        ('first_bits',[U]*3+[P]),('one_bit',[U]*3+[P]),
                        ('sieve',[U]*5+[P,P,P])]:
        fn=getattr(lib,name)
        fn.argtypes=params
        fn.restype=None
    print('n u v count')
    with ThreadPoolExecutor(max_workers=o.threads) as pool:
        for v in range(1,o.last):
            sizes={u:o.last for u in range(max(3,v),o.last)}
            if v<=2:sizes[2]=min(o.last,18)
            result=count(lib,pool,o.threads,v,sizes)
            for u,seq in sorted(result.items()):
                for n in range(u+1,sizes[u]+1):
                    print(n,u,v,seq[n])
            print('',end='',flush=True)

if __name__=='__main__':main()
