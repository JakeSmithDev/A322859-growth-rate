"""Stress the first-order correction with four separate perturbations."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
import json
from pathlib import Path
import tempfile
import edge

def main():
    source=Path('data/edge.json')
    raw=json.loads(source.read_text(encoding='ascii'))
    with redirect_stdout(StringIO()):
        a,b,c,d=edge.verify(source,48)
    tests=[('A',2),('B',1),('L',2),('M',2)]
    # L and M change by a polynomial zero at both endpoints.
    for key,j in tests:
        s=raw['den']
        q=s//10**10
        data={'den':s}
        for i in 'ABLM':
            data[i]=raw[i][:33]
        # Repair exact continuity after truncating the series.
        dl=s-sum(data['L'][::2])+sum(data['L'][1::2])
        dr=sum(data['M'][::2])-sum(data['L'])
        data['den']*=2
        for i in 'ABLM':
            data[i]=[2*z for z in data[i]]
        data['L'][0]+=dl+dr
        data['L'][1]+=dr-dl
        data[key][j]+=2*q
        if key in 'LM':data[key][0]-=2*q
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/'moved.json'
            p.write_text(json.dumps(data),encoding='ascii')
            with redirect_stdout(StringIO()) as out:
                l,h,u,v=edge.verify(p,14,corrected=True)
        assert l<a<b<h and u<c<d<v
        assert h-l<F(1,10**15) and v-u<F(1,10**15)
        delta,=[z.split()[-1] for z in out.getvalue().splitlines()
                if z.startswith('correction rounded')]
        # The corner stays fixed for both vacancy perturbations.
        if key in 'AB':assert abs(F(delta))>F(1,10**14)
        else:assert abs(F(delta))<F(1,10**15)
        print(key,'index',j,'correction floor',delta,'rho width <=',edge.decimal(h-l,20,True))
    print('All four corrected intervals strictly contain the unperturbed degree-160 intervals.')

if __name__=='__main__':main()
