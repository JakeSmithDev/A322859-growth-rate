"""cuBLAS signed-byte exact products. Only integer paths are used."""
import ctypes as ct
from cuda_driver import library,p,i32

class IntegerMM:
    def check(self,r):
        if r:
            raise RuntimeError("cuBLAS status "+str(r))
    def __init__(self):
        self.lib=library('cublas')
        self.handle=p()
        self.check(self.lib.cublasCreate_v2(ct.byref(self.handle)))
        self.one=i32(1)
        self.zero=i32(0)
    def product(self,l,r,out,m,n,k,ldl=None,ldr=None):
        # Row-major L(m,k), R(n,k) -> C(m,n) = L R^t.
        # The library uses column-major, hence the exchange of operands.
        # 3 = CUDA_R_8I, 10 = CUDA_R_32I, 72 = CUBLAS_COMPUTE_32I
        # Signed bytes have absolute product at most 2^14.
        if not 0<k<131072 or (k%4):
            raise ValueError("bad inner dimension")
        ldl=k if ldl is None else ldl
        ldr=k if ldr is None else ldr
        if min(ldl,ldr)<k or ldl%4 or ldr%4:
            raise ValueError("bad leading dimension")
        self.check(self.lib.cublasGemmEx(self.handle,1,0,n,m,k,ct.byref(self.one),
             r,3,ldr,l,3,ldl,ct.byref(self.zero),out.ptr,10,n,72,99))
    def close(self):
        self.check(self.lib.cublasDestroy_v2(self.handle))
    def __enter__(self):
        return self
    def __exit__(self,*_):
        self.close()
