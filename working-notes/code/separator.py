"""Three successive counts from a single cut of the score set.

For odd K, width 2K, fix the K-1 middle bits up to reflection. An odd
left prefix has the bottom endpoint, an odd right prefix has the top
endpoint. The blocks odd/odd, odd/even and even/odd suffice. See §12.10.
Requires NumPy, NVRTC, cuBLAS and the small separator_sum.c host library.
Run separator_read.py afterwards to check coverage and recover the counts.
"""
import argparse
from contextlib import ExitStack
import ctypes as ct
from hashlib import sha256
from math import comb
from pathlib import Path
import sys,time
import numpy as np
from cuda_driver import Cuda
from integer_mm import IntegerMM

def revbits(x,d):
    y=0
    for j in range(d):
        y=(y<<1)|(x&1)
        x=x>>1
    return y

def digits(base,j):
    for i in range(1,10):
        if base**j<=127*((1<<(8*i))-1)//255:
            return i
    raise OverflowError()

def align(n,d=32):
    return (n+d-1)//d*d

def representatives(k):
    return [m for m in range(1<<(k-1)) if m<=revbits(m,k-1)]

def blocks(k,chunk):
    a=representatives(k)
    for i,start in enumerate(range(0,len(a),chunk)):
        yield i,a[start:start+chunk]

def aggregate(library):
    fn=ct.CDLL(str(library.resolve())).aggregate
    fn.argtypes=[ct.c_int]*4+[ct.c_void_p]*3
    fn.restype=ct.c_int
    return fn

class Overlap:
    """Temporary smaller-class data, split by middle, then high bits."""
    def __init__(self,folder,k,library):
        self.base=folder
        self.base.mkdir(exist_ok=True,parents=True)
        self.k=k
        self.select=ct.CDLL(str(library.resolve())).select_values
        self.select.argtypes=[ct.c_int]*3+[ct.c_void_p]*3
        self.select.restype=ct.c_int
        self.lengths=np.empty(1<<((k-3)//2),np.uint16)
        self.values=np.empty(1<<(k-2),np.uint64)
    def begin(self,index):
        self.hash=sha256()
        self.size=0
        self.file=self.base/f'smaller-{self.k:02}-{index:06}.bin'
        self.f=self.file.with_suffix('.tmp').open('wb')
    def add(self,m,out):
        for tr,u in enumerate((m,revbits(m,self.k-1))):
            if tr and m==u:break
            length=self.select(self.k,u,tr,out[tr+1,1].ctypes.data,
                               self.lengths.ctypes.data,self.values.ctypes.data)
            if length<0 or int(self.lengths.sum())!=length:
                raise ArithmeticError(('selection',m,tr))
            for x in (u.to_bytes(4,'little'),self.lengths,self.values[:length]):
                self.f.write(x)
                self.hash.update(x)
            self.size+=length
    def finish(self):
        self.f.close()
        self.file.with_suffix('.tmp').replace(self.file)
        return self.size,self.hash.hexdigest()

class Cut:
    def __init__(self,c,mm,stack,k,library,timed=False,cache=0):
        self.c=c
        self.mm=mm
        self.k=k
        assert k%2==1 and 3<=k<=19 and sys.byteorder=='little'
        self.a=(k+1)//2
        self.r=1<<(self.a-1)
        self.times={}
        self.timed=timed
        self.stack=stack
        self.aggregate=aggregate(library)
        code=Path(__file__).with_suffix('.cu').read_text(encoding='ascii')
        names=['advanceL','advanceR','convert','combine','reference','collapse']
        self.fn=dict(zip(names,c.load(f'#define K {k}\n'+code,names)))
        self.masks=[]
        size=self.r**2
        self.out={(mode,q):self.buf(size*16) for mode in range(3) for q in range(1+(mode>0))}
        maxn=0
        raw=np.arange(1<<(k-1),dtype=np.uint32)
        pop=np.bitwise_count(raw)
        last=raw[:0]
        for j in range(k+1):
            # For the K-slot products the left masks first omit, then contain
            # bit K-1. The right masks are their complements in [K]_0.
            new=raw[pop==j]
            p,q=align(len(new)),align(len(last))
            left=np.full(p+q,0xffffffff,dtype=np.uint32)
            left[:len(new)]=new
            left[p:p+len(last)]=last+(1<<(k-1))
            right=left^((1<<k)-1)
            self.masks.append((self.upload(left),self.upload(right),p,q))
            maxn=max(maxn,p+q)
            last=new
        assert maxn<131072
        self.excess=self.buf(4)
        self.excess.clear()
        self.src=self.buf(4*size*9*9)
        self.dig={(s,t,d):self.buf(self.r*maxn*9)
                  for s in 'LR' for t in range(2) for d in range(1+(s=='L'))}
        self.one=self.upload(np.ones(self.r,np.uint64))
        self.tables={(s,t):self.buf((8*self.r)<<k) for s in 'LR' for t in range(2)}
        self.scratch=self.buf((8*self.r)<<k)
        self.cache=cache
        self.storage={(t,h):self.buf((8*self.r)<<k)
                      for t in range(2) for h in range(1,cache+1)}
        self.keys={}
        self.prefix=self.buf(self.r*4)
        self.raw=np.arange(self.r,dtype=np.uint32)
        self.stats=np.zeros((3,2*k+1,6,3),dtype='<u8')
        self.bins=np.zeros((3,2*k+1,6,2),dtype='<u8')
        assert self.bins.ctypes.data%16==0
    def buf(self,n):
        return self.stack.enter_context(self.c.buf(n))
    def upload(self,a):
        return self.stack.enter_context(self.c.upload(a))
    def measure(self,name,t):
        if self.timed:
            self.c.sync()
            self.times[name]=self.times.get(name,0)+time.perf_counter()-t
    def build(self,s,t,m):
        # t=1 denotes even: drop a forced zero bit and translate by 1.
        t0=time.perf_counter()
        x=self.raw+(m<<(self.a-1)) if t else self.raw*2+1+(m<<self.a)
        self.prefix.put(x)
        width=self.a-t+self.k-1
        prev=self.one
        levels=self.cache if s=='R' else 0
        start=1
        for h in range(1,levels+1):
            # The last h bits of the middle have not yet been used.
            if self.keys.get((t,h))==m%(1<<(self.k-1-h)):
                prev=self.storage[t,h]
                start=width-h+1
                break
        for i in range(start,width+1):
            h=width-i
            if 1<=h<=levels:
                self.keys[t,h]=m%(1<<(self.k-1-h))
                dest=self.storage[t,h]
            else:
                dest=self.scratch if h%2 else self.tables[s,t]
            self.c.launch(self.fn['advance'+s],(align(1<<min(i,self.k),128)//128,self.r),128,
                          [prev,dest,self.prefix,i])
            prev=dest
        self.measure('dp'+s,t0)
    def pack(self,s,t,j,x,p,weight):
        u=self.dig[s,t,(j&1) if s=='L' else 0]
        card=j if s=='L' else self.k-j
        a=self.a-t
        d=digits(min(a+self.k-card,a+weight),card)
        self.c.launch(self.fn['convert'],(align(p,128)//128,self.r),128,
                      [self.tables[s,t],x,p,d,u,self.excess])
        return (u,d,p)
    def product(self,left,right,n,skip,dest):
        x,l,p=left
        y,r,q=right
        assert 0<n<=p and n+skip<=q
        t=time.perf_counter()
        self.mm.product(x.at(),y.at(skip),self.src,self.r*l,self.r*r,n,p,q)
        self.measure('mm',t)
        t=time.perf_counter()
        self.c.launch(self.fn['combine'],align(self.r**2,128)//128,128,
                      [self.src,dest,self.r,self.r,l,r])
        self.measure('rejoin',t)
    def run(self,m):
        mr=revbits(m,self.k-1)
        assert m<=mr and 0<=m<(1<<(self.k-1))
        other=int(m<mr)
        for (s,t) in self.tables:
            if other or (s,t)!=('L',1):
                self.build(s,t,m if s=='L' else mr)
        for x in self.out.values():x.clear()
        previous=None
        for j,(a,b,p,q) in enumerate(self.masks):
            length=p+q
            t=time.perf_counter()
            left=[self.pack('L',u,j,a,length,m.bit_count()) for u in range(1+other)]
            right=[self.pack('R',u,j,b,length,m.bit_count()) for u in range(2)]
            self.measure('digits',t)
            for mode,(x,y) in enumerate(((0,0),(0,1),(1,0))):
                if mode==2 and not other:continue
                self.product(left[x],right[y],length,0,self.out[mode,0])
                if mode and q:
                    # L of size j-1 omitting bit K-1. R complements L plus that bit.
                    self.product(previous[x],right[y],q,p,self.out[mode,1])
            previous=left
        t=time.perf_counter()
        out={key:d.get((self.r,self.r,2),np.uint64)
             for key,d in self.out.items() if other or key[0]!=2}
        if self.excess.get(1)[0]:raise ArithmeticError('lost a balanced digit')
        self.measure('copy',t)
        return out
    def total(self,m,out):
        self.bins.fill(0)
        other=int(m<revbits(m,self.k-1))
        for mode in range(2+other):
            status=self.aggregate(self.k,m,mode,1+(mode==0 and other),
                                  out[mode,0].ctypes.data,
                                  out[mode,1].ctypes.data if mode else None,
                                  self.bins.ctypes.data)
            if status:raise ArithmeticError(('host check',m,mode,status))
        # A third zero limb allows exact Python summation across all middles.
        self.stats[...,:2]=self.bins
        return int.from_bytes(self.stats.tobytes(),'little')
    def reference(self,masks,l):
        # Reduce the independent slot-subset sum in Z/(2^128).
        pieces=1<<max(self.k-5,0)
        cap=min(len(masks),1<<max(0,25-self.k))
        result=np.empty((len(masks),2),np.uint64)
        with self.c.buf(cap*8) as x,self.c.buf(cap*pieces*16) as y,self.c.buf(cap*16) as z:
            for a in range(0,len(masks),cap):
                n=min(cap,len(masks)-a)
                x.put(masks[a:a+n])
                self.c.launch(self.fn['reference'],align(n<<self.k,128)//128,128,[x,y,n,l])
                if pieces>=1024:
                    self.c.launch(self.fn['collapse'],n,256,[y,z,pieces])
                    result[a:a+n]=z.get((n,2),np.uint64)
                    continue
                raw=y.get((n,pieces,4),np.uint32).sum(1,dtype=np.uint64)
                for j in range(1,4):raw[:,j]+=raw[:,j-1]>>32
                raw=raw.astype('<u4').view('<u8')
                result[a:a+n]=raw
        return result
    def samples(self,m,out,n,pending):
        rng=np.random.default_rng(1000000*self.k+m)
        if n>=self.r**2:
            x,y=np.indices((self.r,self.r),dtype=np.uint64).reshape(2,-1)
        else:
            x,y=rng.integers(0,self.r,(2,n),dtype=np.uint64)
            if n>=4:
                x[:4]=[0,0,self.r-1,self.r-1]
                y[:4]=[0,self.r-1,0,self.r-1]
        for (mode,j),values in out.items():
            z=(2*x+(mode!=2))+(m<<self.a)+(revbits(2*y+(mode!=1),self.a)<<(self.a+self.k-1))
            pending[j].append((z,values[x,y]))
        return len(x)*len(out)
    def verify(self,pending):
        for j,arr in enumerate(pending):
            if not arr:continue
            z=np.concatenate([x for x,y in arr])
            got=np.concatenate([y for x,y in arr])
            want=self.reference(z,self.k-j)
            if not np.array_equal(got,want):
                i=np.flatnonzero((got!=want).any(axis=1))[0]
                raise ArithmeticError(('independent reference',self.k-j,int(z[i]),got[i],want[i]))
            arr.clear()

def unpack(k,total):
    count=3*(2*k+1)*6
    data=total.to_bytes(count*24,'little')
    fields=[int.from_bytes(data[i:i+24],'little') for i in range(0,len(data),24)]
    result=[]
    for i in range(3):
        n=2*k-i
        group=[]
        for t in range(2*k+1):
            j=6*((2*k+1)*i+t)
            s,x,y,z0,z1,z2=fields[j:j+6]
            z=z0+(z1<<64)+(z2<<128)
            if t==0 or t>n:
                assert not (s or x or y or z)
            else:group.append((s,x,y,z))
        result.append(group)
    return result

def run(o):
    with Cuda(o.device) as c,IntegerMM() as mm,ExitStack() as stack:
        cut=Cut(c,mm,stack,o.k,o.library,o.times,o.cache)
        overlap=Overlap(o.overlap,o.k,o.library) if o.overlap else None
        print('separator',o.k,'chunk',o.chunk,'mod',o.mod,'offset',o.offset,'device',o.device,flush=True)
        start=time.perf_counter()
        jobs=blocks(o.k,o.chunk) if not o.middle else [(0,o.middle)]
        for i,ms in jobs:
            if i%o.mod!=o.offset or i<o.first or (o.last is not None and i>o.last):continue
            t=time.perf_counter()
            h=sha256()
            total=0
            checked=0
            pending=[[],[]]
            cut.times.clear()
            if overlap:overlap.begin(i)
            for j,m in enumerate(ms):
                t0=time.perf_counter()
                out=cut.run(m)
                t1=time.perf_counter()
                total+=cut.total(m,out)
                if overlap:overlap.add(m,out)
                cut.measure('host',t1)
                t2=time.perf_counter()
                for v in out.values():h.update(v)
                cut.measure('hash',t2)
                if o.samples and (j==0 or o.audit_all):
                    checked+=cut.samples(m,out,o.samples,pending)
                    if len(pending[0])*o.samples>=1024:cut.verify(pending)
                if o.times:
                    print('profile',m,'seconds',round(t1-t0,6),round(t2-t1,6),file=sys.stderr,flush=True)
            cut.verify(pending)
            prefix='pilot' if o.middle else 'block'
            print(prefix,i,len(ms),ms[0],ms[-1],checked,h.hexdigest())
            for idx,group in enumerate(unpack(o.k,total)):
                print('width',2*o.k-idx,*(v for row in group for v in row))
            tm=round(time.perf_counter()-t,5)
            extra=('overlap',*overlap.finish()) if overlap else ()
            print('end',i,'seconds',tm,*extra,flush=True)
            print('finished',i,len(ms),'matched',checked,'seconds',tm,file=sys.stderr,flush=True)
            if o.times:print('timing',cut.times,file=sys.stderr,flush=True)
        print('done',o.k,'seconds',round(time.perf_counter()-start,5),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--k',type=int,default=19)
    p.add_argument('--device',type=int,default=0)
    p.add_argument('--library',type=Path,required=True)
    p.add_argument('--times',action='store_true')
    p.add_argument('--cache',type=int,default=0,help='levels of right-prefix memory')
    p.add_argument('--overlap',type=Path,help='save low words for separate comparison')
    p.add_argument('--audit-all',action='store_true')
    p.add_argument('--samples',type=int,default=32)
    p.add_argument('--middle',type=int,nargs='+')
    p.add_argument('--chunk',type=int,default=256)
    p.add_argument('--mod',type=int,default=1)
    p.add_argument('--offset',type=int,default=0)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--last',type=int)
    o=p.parse_args()
    if not (3<=o.k<=19 and o.k%2 and o.chunk>0 and o.samples>=0
            and 0<=o.offset<o.mod and 0<=o.cache<o.k and not (o.middle and o.overlap)):
        p.error('invalid size or split')
    run(o)
