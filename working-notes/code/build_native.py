"""Compile the optional C11 helpers. No network access, no dependency installation."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
EXT='.dll' if os.name=='nt' else '.dylib' if sys.platform=='darwin' else '.so'
NAMES=['combine_fast','block_stats','extrema','orbits','spot','moments','slope_count','correction','quadrature_int','defects_pair','minima','coefficient_join','separator_sum','label_hist','label_marks','group_sums','group_extend','insert','reduction','pair_count']

def build(compiler,out,names,native=True):
    out.mkdir(parents=True,exist_ok=True)
    args=[compiler]
    if Path(compiler).stem.lower()=='zig':args.append('cc')
    args+=['-std=c11','-O3','-Wall','-Wextra']
    if native:args+=['-march=native']
    if os.name!='nt':args.append('-fPIC')
    args.append('-dynamiclib' if sys.platform=='darwin' else '-shared')
    for name in names:
        p=out/(name+EXT)
        cmd=args+[str(ROOT/'code'/(name+'.c')),'-o',str(p)]
        print('Building',p.name,'with',Path(compiler).name,flush=True)
        subprocess.run(cmd,check=True)
        if not p.is_file():raise FileNotFoundError(p)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=ROOT/'tmp'/'native')
    p.add_argument('--cc',help='path to clang, gcc, or zig')
    p.add_argument('--generic',action='store_true')
    p.add_argument('--only',nargs='+',choices=NAMES)
    a=p.parse_args()
    cc=a.cc or shutil.which('clang') or shutil.which('gcc') or shutil.which('zig')
    if not cc:
        p.error('specify a C11 compiler with --cc')
    build(cc,a.out,a.only or NAMES,not a.generic)

if __name__=='__main__':main()
