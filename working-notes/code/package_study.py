"""Pack the study from a finished working copy using Python's standard library.

The source tree and the output documents stay untouched. The bundle contains
one top-level folder. SHA256SUMS lists all other members relative to it.
"""
import argparse
import hashlib
from pathlib import Path
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
FOLDER = 'A322859/'
FILES = ['README.md','COMMANDS.md','.gitignore',
         'code/given/verify.py','code/given/results-rows.txt','code/given/results-columns.txt',
         'output/pdf/A322859-core.pdf','output/pdf/A322859-study.pdf',
         'output/markdown/A322859-core.md','output/markdown/A322859-study.md']
PATTERNS = ['code/*.py','code/*.cu','code/*.c','data/*.txt','data/*.json',
            'research/*.md','paper/*.tex','paper/*.md']
NEEDED = ['data/counts.txt','data/fast-counts36.txt','data/orbits36.txt',
          'data/spot-through18.txt','data/recheck.txt','data/recount.txt',
          'data/fit.txt','data/check-counts.txt','data/table-sha256.txt',
          'data/rational-series.txt','data/series-coeff64.txt',
          'data/ratio-bounds.txt','data/figures.txt','research/12b-counts.md']

def inputs():
    names = set(FILES)
    for pat in PATTERNS:
        names.update(p.relative_to(ROOT).as_posix() for p in ROOT.glob(pat))
    for name in NEEDED:
        if name not in names:
            raise FileNotFoundError(name)
    for name in sorted(names):
        path = ROOT / name
        if path.resolve() != path or not path.is_file() or path.stat().st_size==0:
            raise ValueError('missing, empty or indirect input '+name)
        yield name,path.read_bytes()

def package(destination):
    def add(z,name,data):
        # Use fixed ZIP metadata. Repacking the extracted copy with the
        # same Python and zlib versions should give identical bytes.
        info=ZipInfo(FOLDER+name,(1980,1,1,0,0,0))
        info.create_system=3
        info.external_attr=0o100644 << 16
        z.writestr(info,data,compress_type=ZIP_DEFLATED,compresslevel=9)
    destination.parent.mkdir(parents=True,exist_ok=True)
    hashes={}
    with tempfile.TemporaryDirectory(dir=destination.parent) as work:
        path=Path(work)/'bundle.zip'
        with ZipFile(path,'x') as z:
            for name,data in inputs():
                add(z,name,data)
                hashes[name]=hashlib.sha256(data).hexdigest()
            listing=''.join(f'{h}  {name}\n' for name,h in hashes.items()).encode('ascii')
            add(z,'SHA256SUMS',listing)
        with ZipFile(path) as z:
            if z.testzip() is not None or z.read(FOLDER+'SHA256SUMS')!=listing:
                raise ValueError('archive integrity test failed')
            if z.namelist()!=[FOLDER+s for s in [*hashes,'SHA256SUMS']]:
                raise ValueError('unexpected distribution contents')
            for name,h in hashes.items():
                if hashlib.sha256(z.read(FOLDER+name)).hexdigest()!=h:
                    raise ValueError('payload mismatch '+name)
        path.replace(destination)
    print(len(hashes),'files plus SHA256SUMS')
    print('ZIP bytes',destination.stat().st_size)
    print('SHA-256',hashlib.sha256(destination.read_bytes()).hexdigest(),destination.name)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out',type=Path,default=ROOT/'output/A322859-reproduction.zip')
    a=ap.parse_args()
    if a.out.suffix.lower()!='.zip':
        raise ValueError('expected a .zip output path')
    package(a.out.resolve())

if __name__=='__main__':
    main()
