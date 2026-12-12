"""Compare the fast polynomial transforms, trial updates and checkers."""
import io
import contextlib
from random import Random
from pathlib import Path
import tempfile
from argparse import Namespace
import polish
import high_check
import edge
from flint import fmpz_poly as Poly

def main():
    data=Path('data')
    rng=Random(322859)
    powers,cosine=polish.convert_factory()
    lengths=list(range(1,41))+[63,64,65,127,128,129,160,161]
    for n in lengths:
        v=[rng.randint(-1000000,1000000) for _ in range(n)]
        q=powers(v)
        assert q==Poly(edge.powers(v))==high_check.power(v)
        assert cosine(q,n-1)==v
        t=Poly(v)
        assert high_check.cheb_bound(t)==edge.bound_abs(v)
    print('Power maps, cosine inversion and bound checks on',len(lengths),'lengths through',max(lengths))
    print('Input [1,2,3] gives increasing powers',list(map(int,powers([1,2,3]).coeffs())))
    # Exercise both updates on a nonstationary input and independently
    # verify each result at the same precision as the degree-160 certificate.
    with tempfile.TemporaryDirectory() as tmp:
        out=[]
        for case,(method,scaled) in enumerate(((False,False),(True,False),(True,True))):
            t=Path(tmp)/('trial'+str(case)+'.json')
            o=Namespace(degree=160,digits=150,trial=data/'refined.json',export=t,
                        batch=16,limit=25,stop=25,threads=1,laurent=method,
                        interim=None,times=False,scaled=scaled)
            with contextlib.redirect_stdout(io.StringIO()):
                polish.run(o)
                a,b,c,d=high_check.verify(t,120)
            assert round(a,120)==round(b,120) and round(c,120)==round(d,120)
            print('Laurent',method,'scaled',scaled,'rho',edge.decimal(round(a,120),120))
            out.append((a,b,c,d))
        with contextlib.redirect_stdout(io.StringIO()):
            out.append(high_check.verify(data/'edge.json',120))
        for i in (0,2):
            assert max(x[i] for x in out)<min(x[i+1] for x in out)
    print('All four rational intervals have common interior points for both rho and its logarithm.')

if __name__=='__main__':main()
