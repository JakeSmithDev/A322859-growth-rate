"""Check an unpacked copy of the A322859 research files, without downloads.

    python code/recheck.py
    python code/recheck.py arithmetic
    python code/recheck.py kernels

Only 'kernels' needs external Python packages (numpy and python-flint).
This verifies stored certificates, arithmetic and cross-checks of the raw
tables. It does not reconstruct the GPU tables or the large cubature sums.
"""
import argparse
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data'

def normalized(s):
    # Exclude timings alone. Preserve all reported numerical results.
    s=re.sub(r' (?:elapsed )?seconds [0-9]+(?:\.[0-9]+)?','',s)
    return '\n'.join(row.rstrip() for row in s.splitlines()).strip()

def test(raw,script,*args,compare=True,echo=()):
    name=script+'.py'
    print(f'checking {name}',*(x.name if isinstance(x,Path) else x for x in args),flush=True)
    run=subprocess.run([sys.executable,'-B',str(ROOT/'code'/name),*map(str,args)],
                       cwd=ROOT,stdout=subprocess.PIPE,encoding='utf8')
    if run.returncode:
        print(run.stdout)
        raise ArithmeticError(f'{name} exited with status {run.returncode}')
    new=normalized(run.stdout)
    if compare:
        prev=normalized((DATA/(raw+'.txt')).read_text(encoding='utf8'))
        if prev!=new:
            a,b=prev.splitlines(),new.splitlines()
            for i in range(max(len(a),len(b))):
                if a[i:i+1]!=b[i:i+1]:
                    raise ArithmeticError((raw,i+1,'archived',a[i:i+1],'now',b[i:i+1]))
    for line in new.splitlines():
        if line.startswith(echo):print(' ',line)
    return new

def check_manifest():
    path=ROOT/'SHA256SUMS'
    if not path.is_file():
        print('No archive manifest in this working directory.')
        return
    entries=path.read_text(encoding='ascii').splitlines()
    for entry in entries:
        expected,name=entry.split('  ',1)
        p=(ROOT/name).resolve()
        if not p.is_relative_to(ROOT) or hashlib.sha256(p.read_bytes()).hexdigest()!=expected:
            raise ArithmeticError('source or data checksum failed for '+name)
    print('Archive checksums agree for',len(entries),'files.')

def core():
    test('given-verification','given/verify')
    edge=test('edge-check','edge',echo=('rho rounded','log rho rounded'))
    test('seed','seed')
    test('certify','certify')
    other=test('certify-deep','certify','--deep',echo=('sup Phi [','exp(sup Phi) ['))
    for a,b in [('rho','exp(sup Phi)'),('log rho','sup Phi')]:
        def interval(text,prefix):
            line,=[row for row in text.splitlines() if row.startswith(prefix+' [')]
            L,H=map(Decimal,line.split('[')[1].split(']')[0].split(', '))
            if not L<H:raise ArithmeticError(prefix)
            return L,H
        lo,hi=interval(edge,a)
        l,h=interval(other,b)
        if not l<=lo<hi<=h:raise ArithmeticError('certificate disagreement')
    print('Both tight corner enclosures lie inside the independent dual enclosures.')

def arithmetic(n):
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'counts.txt'
        test('check-counts','check_counts','--last',n,'--save',path,
             compare=n==36,echo=('a(0..','All product'))
        if n==36 and path.read_bytes()!=(DATA/'counts.txt').read_bytes():
            raise ArithmeticError('combined table disagreement')
        test('four-check' if n==36 else 'four-through34','four_check','--counts',path,echo=('Delta_4 ',))
        test('prediction' if n==36 else 'prediction-34','prediction','--counts',path,'--end',34)
        test('ratio-bounds' if n==36 else 'ratio-through34','ratio_bounds','--counts',path)
        test('thirds-counts' if n==36 else 'thirds-counts34','thirds_counts','--counts',path)
        test('entropy-bound' if n==36 else 'entropy-bound34','entropy_bound','--counts',path)
        if n==36:test('powerfit','powerfit','--counts',path)
    test('rank-test','rank_test',echo=('All exact subset',))
    test('block-variance','block_variance',echo=('variance in (273)',))
    test('block-check','block_check',echo=('Exact product sums',))
    test('extreme-check','extreme_check',echo=('All 29 rows',))  # Largest products and least products
    test('minima-check','minima_check',echo=('Checked all',))
    test('diagonal-edge','diagonal_edge',echo=('2sigma rounded',))
    test('prefactor-check','prefactor_check',echo=('All 32 finite pairs',))
    test('outer-check','outer_check',echo=('N 256 ',))
    test('odd-check','odd_check',echo=('N 256 ',))
    for name in ['check_diagonal','contour','rate_check','range_check','shape_check',
                 'parity_check','quadrature_check','marked_check']:
        test(name.replace('_','-'),name,echo=('gamma [','c_even [','c_odd [','second difference [','Delta ['))
    test('thirds','thirds',echo=('cos(pi n/3)','cos(2pi n/3)'))
    test('thirds-test','thirds_test')
    test('period-test','period_test',echo=('Direct counts',))
    test('pilot-exact','pilot_checks')
    test('series-check','series_check',DATA/'series-examples.json','--digits',20)
    test('series56-check','series_check',DATA/'series56.json','--digits',32)
    test('series-maps-check','series_check',DATA/'series-maps.json','--digits',21)
    print('Compared exact count tables and checked the arithmetic using the stored quadrature sums.')

def series():
    test('series-disk','series_disk',echo=('All three disk tests',))
    with tempfile.TemporaryDirectory() as tmp:
        out=Path(tmp)/'series-coeff64.txt'
        test('rational-series','rational_series','--order',64,'--save',out,echo=('rho using',))
        if out.read_bytes()!=(DATA/'series-coeff64.txt').read_bytes():
            raise ArithmeticError('incorrect series coefficients')
    print('Recomputed the disk bounds and the first 65 rational coefficients from scratch.')

def kernels():
    test('series-both','series_disk','--engine','both',echo=('Every factor coefficient',))
    test('fredholm-deep','fredholm','--deep',echo=('C [',))
    test('prefactor-pilot','prefactor','--pilot')
    test('prefactor','prefactor','--workers',4,echo=('All prefactor',))
    test('green-check','green_check',echo=('max residual',))
    test('runner-up','runner_up',echo=('2D(0)',))
    test('collision-constants','collision_constants',echo=('kappa_2 ','log C_X derivative '))
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'degree.json'
        test('degree','degree_bound','--save',path)
        if json.loads(path.read_bytes())!=json.loads((DATA/'degree.json').read_bytes()):
            raise ArithmeticError('degree bounds')
    now=test('mixed-response','mixed_response',compare=False)
    if not normalized((DATA/'mixed-response.txt').read_text(encoding='utf8')).endswith(now):
        raise ArithmeticError('response certificate disagreement')
    test('marked-scalar','marked_scalar')
    test('marked-grid','marked_grid')
    print('Recomputed the small determinants, inverse residuals, degree bounds and endpoint grids.')

def main():
    ap=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('group',nargs='?',choices=['core','arithmetic','series','kernels','all'],default='core')
    ap.add_argument('--last',type=int,choices=[34,36],default=36,help=argparse.SUPPRESS)
    a=ap.parse_args()
    check_manifest()
    if a.group in ('core','all'):core()
    if a.group in ('series','all'):series()
    if a.group in ('arithmetic','all'):arithmetic(a.last)
    if a.group in ('kernels','all'):kernels()
    print('All selected checks passed.')

if __name__=='__main__':main()
