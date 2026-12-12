"""Check an unpacked copy of the A322859 research files, without downloads.

    python code/recheck.py
    python code/recheck.py arithmetic
    python code/recheck.py kernels
    python code/recheck.py precision

The 'kernels' group needs numpy and python-flint. 'precision' uses python-flint.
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
    corrected=test('edge-corrected','edge','--corrected','--places',256)
    test('correction-test','correction_test',echo=('All four corrected',))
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
        u,v=interval(corrected,a)
        l,h=interval(other,b)
        if not l<=lo<=u<v<=hi<=h:raise ArithmeticError('certificate disagreement')
    print('Corrected corner intervals inside ordinary corner and independent dual intervals.')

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
    for top in [22,24,26,30]:
        test('defects-check'+str(top),'defects_check',DATA/f'defects{top}.txt',echo=('Checked n=0',))
    test('profile-check','profile_check',echo=('F tests','All profile logs',))
    for top in [16,18]:
        test(f'diagonal-read{top}','diagonal_read',DATA/f'diagonal-sum{top}.txt')
    test('direction-check18','direction_check','--diag',DATA/'diagonal-read18.txt','--through',18)
    head=[DATA/f'diagonal25-head{j}.txt' for j in range(2)]
    test('diagonal-read24','diagonal_read',*head,'--through',24)
    with tempfile.TemporaryDirectory() as tmp:
        for last in [24]:
            path=Path(tmp)/f'directions{last}.txt'
            test('direction-check'+str(last),'direction_check','--diag',DATA/f'diagonal-read{min(25,last)}.txt',
                 '--through',last,'--save',path,echo=('Through n','All directional'))
            if path.read_bytes()!=(DATA/path.name).read_bytes():
                raise ArithmeticError('direction table disagreement')
    test('seven','seven','--last',12,echo=('All comparisons',))
    test('full-alphabet','full_alphabet',echo=('Direct slot-sum',))
    for k in (3,5,7,9,11):
        test('separator-read'+str(k),'separator_read',DATA/f'separator{k}.txt',
             '--details','--counts',DATA/'counts.txt',echo=('K ',))
    test('separator-read11-cross','separator_read',DATA/'separator11-cross.txt',
         '--details','--counts',DATA/'counts.txt')
    test('separator-coverage11','separator_cross',DATA/'separator11-cross.txt',
         '--source',DATA/'separator-coefficients11.txt','--k',11,'--bottom',10,'--block',13)
    test('separator-audit11','separator_audit',echo=('Entries in','Dense pilot','All score-cut',))
    test('rank-test','rank_test',echo=('All exact subset',))
    test('block-variance','block_variance',echo=('variance in (273)',))
    test('law-distance','law_distance',echo=('total variation',))
    test('label-kernel','label_kernel',echo=('central square-root',))
    test('label-check','label_check',echo=('Checked label bins',))
    test('label-pairs','label_pairs',echo=('Checked vacancy matrices',))
    test('block-check','block_check',echo=('Exact product sums',))
    test('group-check','group_check',echo=('Both strict','conditional multiplier'))
    test('pair-check','pair_check',echo=('probability root rounded','All hexagon'))
    test('group-width','group_width',echo=('Verified ',))
    test('extension-check','extension_check','--last',11,echo=('Verified ',))
    test('insert-check','insert_check','--last',16,echo=('Verified ',))
    test('insert-support','insert_support','--last',256,'--direct',40,echo=('Verified ',))
    test('reduction-check','reduction_check',echo=('Verified ',))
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
    test('eighth','eighth',echo=('eighth cosine','eighth sine'))
    test('eighth-patterns','eighth_patterns')
    test('eighth-uniform','eighth_uniform')
    test('prediction-36','prediction','--counts',DATA/'counts36.txt','--end',36)
    test('thirds-forecast36','thirds_counts','--counts',DATA/'counts36.txt','--cut',36)
    test('eighth-counts36','eighth_counts','--counts',DATA/'counts36.txt','--cut',36)
    test('brackets36','brackets','--counts',DATA/'counts36.txt')
    test('eighth-slopes','eighth_slopes',echo=('Orientations ',))
    test('eighth-integer','eighth_integer',echo=('Direct entries ',))
    test('coefficient-audit16','coefficient_check','--last',16,echo=('All a(n) match',))
    for places,source in [(512,'edge640'),(1024,'edge1280'),(2048,'double1280'),(4096,'double2560')]:
        test(f'height{places}-check','height_check',DATA/f'height{places}.json',
             '--source',DATA/(source+'-check.txt'),echo=('Checked ',))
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
    test('group-constant','group_constant',echo=('one-parity constant',))
    test('prefactor-pilot','prefactor','--pilot')
    test('prefactor','prefactor','--workers',4,echo=('All prefactor',))
    test('green-check','green_check',echo=('max residual',))
    test('law-projection-check','law_projection','--read',DATA/'law.json',
         compare=False,echo=('Stored error',))
    test('law-inverse-check','law_inverse','--read',DATA/'law-inverse.json',
         echo=('valid variance','Both independent',))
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
    test('insert-bound','insert_bound',echo=('All insertion',))
    print('Recomputed the small determinants, inverse residuals, degree bounds and endpoint grids.')

def precision():
    test('polish-test','polish_test',echo=('All four rational',))
    intervals={'rho':[], 'log rho':[]}
    for degree,p,q in [(160,120,256),(640,512,1024),(1280,1024,2048),(2560,2048,4096)]:
        src=DATA/('edge.json' if degree==160 else f'edge{degree}.json')
        cross=['--cross'] if degree==160 else []
        for n,stem,flags in [(p,'high' if degree==160 else 'edge',[]),(q,'double',['--corrected'])]:
            result=test(f'{stem}{degree}-check','high_check',src,'--places',n,*flags,*cross)
            for key,out in intervals.items():
                row=next(x for x in result.splitlines() if x.startswith(key+' ['))
                a,b=map(Decimal,row.split('[')[1].split(']')[0].split(', '))
                if not a<b:raise ArithmeticError('invalid interval')
                out.append((a,b))
    for key,out in intervals.items():
        if not max(a for a,b in out)<min(b for a,b in out):
            raise ArithmeticError(key+' intervals disagree')
    print('All high precision intervals overlap for each of the two quantities.')

def main():
    ap=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('group',nargs='?',choices=['core','arithmetic','series','kernels','precision','all'],default='core')
    ap.add_argument('--last',type=int,choices=[34,36],default=36,help=argparse.SUPPRESS)
    a=ap.parse_args()
    check_manifest()
    if a.group in ('core','all'):core()
    if a.group in ('series','all'):series()
    if a.group in ('arithmetic','all'):arithmetic(a.last)
    if a.group in ('kernels','all'):kernels()
    if a.group in ('precision','all'):precision()
    print('All selected checks passed.')

if __name__=='__main__':main()
