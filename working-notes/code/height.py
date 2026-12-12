"""Generate witnesses for height_check.py using python-flint integer matrices.
The checker does not use lattice reduction. Only the exported integers matter.
"""
import argparse
from pathlib import Path
import time,json,sys
from flint import fmpz_mat as Mat
from height_check import cases,interval,powers,weights,verify,check

def make(data,key,L,chunk,profile=False):
    start=time.monotonic()
    kind,b,d=key
    w=weights(d,kind)
    R=powers(data,b,d,L)
    a=sum(w[1:])
    scales=[0]+[max(1,a//v) for v in w[1:]]
    t=d+1
    U=Mat([[int(i==j) for j in range(t)] for i in range(t)])
    step=chunk if chunk>0 else L
    for lo in range(0,L,step):
        shift=max(0,L-lo-step)
        M=Mat([[R[i]>>shift]+[scales[i] if i==j else 0 for j in range(1,t)] for i in range(t)])
        M=U*M
        reduced,T=M.lll(transform=True)
        assert T*M==reduced
        U=T*U
        if profile:
            print('partial',L-shift,'seconds',round(time.monotonic()-start,3),flush=True)
    V=U.inv(integer=True)
    y=[hex(int(V[0,j])) for j in range(t)]
    doc=dict(kind=kind,b=b,d=d,bits=L,z=y)
    s,v=verify(doc,data)
    print(kind,b,d,'L',L,'binary exponent',(s//v).bit_length()-1,
          'seconds',round(time.monotonic()-start,3),flush=True)
    return doc

def run(o):
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    data=interval(o.source)
    L=o.bits or (data[2]//10**8).bit_length()-1
    jobs={('measure',b,d) for k in o.orders for b,B,d in cases(k)}
    jobs.update(('coefficient',1,d) for d in o.degrees)
    jobs.update(('measure',b,d) for b,d in o.extra)
    result=dict(orders=o.orders,proof=[])
    if o.resume:
        result['proof']=json.loads(o.export.read_text(encoding='ascii'))['proof']
        for row in result['proof']:
            key=(row['kind'],row['b'],row['d'])
            if row['bits']!=L or key not in jobs:raise ValueError('unexpected old entry')
            verify(row,data)
            jobs.remove(key)
    for job in sorted(jobs,key=lambda z:(z[2],z[0],z[1])):
        result['proof'].append(make(data,job,L,o.chunk,o.profile))
        o.export.write_text(json.dumps(result,indent=1)+'\n',encoding='ascii')
    check(o.export,o.source)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,required=True)
    p.add_argument('--export',type=Path,required=True)
    p.add_argument('--orders',type=int,nargs='*',default=[])
    p.add_argument('--degrees',type=int,nargs='*',default=[])
    p.add_argument('--extra',type=int,nargs=2,action='append',default=[])
    p.add_argument('--bits',type=int)
    p.add_argument('--chunk',type=int,default=128)
    p.add_argument('--profile',action='store_true')
    p.add_argument('--resume',action='store_true')
    run(p.parse_args())
