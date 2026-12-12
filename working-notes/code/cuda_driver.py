"""Small CUDA driver and NVRTC adapter. No compilation or downloads on import."""
import ctypes as ct
import os
from pathlib import Path
import sys
import numpy as np

p = ct.c_void_p
u64 = ct.c_uint64
u32 = ct.c_uint32
i32 = ct.c_int32
sz = ct.c_size_t

def stringarg(s):
    return ct.c_char_p(s.encode('utf-8'))

_dirs = []
def library(name):
    if name=='cuda':
        if os.name=='nt':
            return ct.WinDLL('nvcuda.dll')
        return ct.CDLL('libcuda.so.1')
    folder = {'nvrtc':'cuda_nvrtc','cublas':'cublas'}[name]
    if os.name=='nt':
        filename = name+'64_*.dll'
        paths = [Path(z)/'nvidia'/folder/'bin' for z in sys.path]
        if os.environ.get('CUDA_PATH'):
            paths += [Path(os.environ['CUDA_PATH'])/'bin']
        if os.environ.get(name.upper()+'_DIR'):
            paths.insert(0,Path(os.environ[name.upper()+'_DIR']))
        for d in paths:
            candidates = sorted(f for f in d.glob(filename) if '.alt.' not in f.name)
            if candidates:
                _dirs.append(os.add_dll_directory(str(d.resolve())))
                return ct.WinDLL(str(candidates[-1].resolve()))
        return ct.WinDLL({'nvrtc':'nvrtc64_120_0.dll','cublas':'cublas64_12.dll'}[name])
    else:
        paths = [Path(z)/'nvidia'/folder/'lib' for z in sys.path]
        for d in paths:
            for f in d.glob('lib'+name+'.so*'):
                return ct.CDLL(str(f.resolve()))
        return ct.CDLL('lib'+name+'.so')

def compile_cuda(text, arch, extra=(), verbose=False):
    nv = library('nvrtc')
    prog = p()
    nv.nvrtcGetErrorString.restype = ct.c_char_p
    def check(status):
        if status:
            raise RuntimeError(nv.nvrtcGetErrorString(status).decode())
    check(nv.nvrtcCreateProgram(ct.byref(prog),stringarg(text),stringarg("count.cu"),0,None,None))
    try:
        opts = [f'--gpu-architecture=sm_{arch}','--std=c++17',*extra]
        os_ = (ct.c_char_p*len(opts))(*(s.encode('ascii') for s in opts))
        rc = nv.nvrtcCompileProgram(prog,len(opts),os_)
        n = sz()
        check(nv.nvrtcGetProgramLogSize(prog,ct.byref(n)))
        log = ct.create_string_buffer(n.value)
        check(nv.nvrtcGetProgramLog(prog,log))
        if rc or verbose:
            print(log.value.decode('utf-8','replace'),file=sys.stderr,flush=True)
        check(rc)
        check(nv.nvrtcGetCUBINSize(prog,ct.byref(n)))
        buf = ct.create_string_buffer(n.value)
        check(nv.nvrtcGetCUBIN(prog,buf))
        return buf.raw
    finally:
        check(nv.nvrtcDestroyProgram(ct.byref(prog)))

class Buffer:
    def __init__(self, cuda, n):
        self.cuda = cuda
        self.ptr = u64()
        self.size = int(n)
        if n:
            cuda.call('cuMemAlloc_v2',ct.byref(self.ptr),sz(n))
    def free(self):
        if self.ptr.value:
            self.cuda.call('cuMemFree_v2',self.ptr)
            self.ptr.value=0
    def __enter__(self):
        return self
    def __exit__(self,*_):
        self.free()
    def at(self,offset=0):
        if not 0<=offset<=self.size:
            raise IndexError(offset)
        return u64(self.ptr.value+int(offset))
    def clear(self, n=None, offset=0):
        if n is None:
            n=self.size-offset
        if n<0 or n+offset>self.size:
            raise IndexError(n)
        self.cuda.call('cuMemsetD8_v2',self.at(offset),0,sz(n))
    def put(self,a,offset=0):
        a=np.ascontiguousarray(a)
        if offset+a.nbytes>self.size:
            raise ValueError("array does not fit in device buffer")
        self.cuda.call('cuMemcpyHtoD_v2',self.at(offset),p(a.ctypes.data),sz(a.nbytes))
    def get(self,shape,dtype=np.uint32,offset=0):
        a=np.empty(shape,dtype)
        if offset+a.nbytes>self.size:
            raise ValueError("array does not fit in device buffer")
        self.cuda.call('cuMemcpyDtoH_v2',p(a.ctypes.data),self.at(offset),sz(a.nbytes))
        return a

class Cuda:
    def call(self,name,*args):
        rc=getattr(self.lib,name)(*args)
        if rc:
            msg=ct.c_char_p()
            self.lib.cuGetErrorString(rc,ct.byref(msg))
            raise RuntimeError((name,rc,msg.value))
    def __init__(self,index=0):
        self.lib=library('cuda')
        self.call('cuInit',0)
        self.dev=i32()
        self.call('cuDeviceGet',ct.byref(self.dev),int(index))
        self.ctx=p()
        self.call('cuDevicePrimaryCtxRetain',ct.byref(self.ctx),self.dev)
        self.call('cuCtxSetCurrent',self.ctx)
        self.arch=self.attr(75)*10+self.attr(76)
        self.sm=self.attr(16)
        self.modules=[]
    def attr(self,kind):
        v=i32()
        self.call('cuDeviceGetAttribute',ct.byref(v),kind,self.dev)
        return v.value
    def buf(self,nbytes):
        return Buffer(self,nbytes)
    def upload(self,x):
        b=self.buf(x.nbytes)
        b.put(x)
        return b
    def sync(self):
        self.call('cuCtxSynchronize')
    def load(self,source,names,verbose=False):
        mod=p()
        binary=compile_cuda(source,self.arch,verbose=verbose)
        self.call('cuModuleLoadData',ct.byref(mod),ct.c_char_p(binary))
        self.modules.append(mod)
        funcs=[]
        for name in names:
            f=p()
            self.call('cuModuleGetFunction',ct.byref(f),mod,stringarg(name))
            funcs.append(f)
        return funcs
    def launch(self,func,grid,block,args,shared=0):
        def xyz(v):
            t=v if isinstance(v,tuple) else (v,)
            return tuple(int(z) for z in t)+(1,)*(3-len(t))
        packed=[a.ptr if isinstance(a,Buffer) else i32(a) if isinstance(a,(int,np.integer)) else a for a in args]
        a=(p*len(packed))(*(ct.addressof(s) for s in packed))
        self.call('cuLaunchKernel',func,*xyz(grid),*xyz(block),int(shared),None,a,None)
    def close(self):
        self.sync()
        for mod in self.modules:
            self.call('cuModuleUnload',mod)
        self.modules.clear()
        self.call('cuDevicePrimaryCtxRelease',self.dev)
    def __enter__(self):
        return self
    def __exit__(self,*_):
        self.close()
