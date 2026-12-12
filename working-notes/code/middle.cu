// Balanced split. Right profiles are a signed permutation of a subset
// of the left profiles. Only exact zero columns can be dropped.
extern "C" __global__ void partner(const Byte *L,Byte *R,const U *map,
          U stride,U pa,U pb,U a,U b){
    U j=threadIdx.x+blockIdx.x*blockDim.x;
    U i=blockIdx.y;
    if(j>=stride) return;
    U target=map[j],idx=target&65535u;
    Byte v=i>=b?0:L[((W)blockIdx.z*pa+i+a-b)*stride+idx];
    R[((W)blockIdx.z*pb+i)*stride+j]=(target>>31)?-v:v;
}

// One column per thread, with 64 groups sharing the work over rows.
extern "C" __global__ void active(const Byte *x,U rows,U stride,U *flags) {
    U j=threadIdx.x+blockIdx.x*blockDim.x;
    if(j>=stride) return;
    U bits=0;
    for(U y=blockIdx.y;y<rows;y+=gridDim.y)
        bits|=(U)x[(W)y*stride+j];
    flags[blockIdx.y*stride+j]=bits;
}

extern "C" __global__ void skinny(const Byte *x,Byte *out,const U *indices,
                 U count,U pad,U stride) {
    U j=threadIdx.x+blockIdx.x*blockDim.x;
    U i=blockIdx.y;
    if(j>=pad) return;
    out[(W)i*pad+j]=j<count?x[(W)i*stride+indices[j]]:0;
}
