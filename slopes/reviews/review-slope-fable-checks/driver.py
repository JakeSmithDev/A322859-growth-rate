import sys, importlib.util, io, contextlib
base = sys.argv[1]
sys.path.insert(0, sys.argv[2])          # certificate-snapshot/code  (certify.py; outside the slope snapshot)
sys.path.insert(0, sys.argv[3])          # referee's shim for edge.py
spec = importlib.util.spec_from_file_location('rate_check', base + '/code/rate_check.py')
rc = importlib.util.module_from_spec(spec); spec.loader.exec_module(rc)
import json
rows = json.loads(open(base + '/data/rates.json', encoding='ascii').read())
only = sys.argv[4] if len(sys.argv) > 4 else None
for t in rows:
    if only and '%d,%d' % (t['u'], t['v']) != only: continue
    rc.check(t)
