// Row-first count of the orderings of a k-set, k<=12. NVRTC, C++17.
// N is the width of the masks. K and R are the full and tail sizes.
using U=unsigned;
__device__ __forceinline__ U low(U v) {return v & (0u-v);}
template<int D> __device__ __forceinline__ U count(U m, U a) {
    if constexpr(D==1) return (m&a)==0u;
    else if constexpr(D==2){
        U x=low(m), y=m^x, b=a<<1;
        return (((x&a)|(y&(b|(x<<1))))==0u) + (((y&a)|(x&b))==0u);
    } else {
        U z=0;
        for(U t=m&~a;t;t&=t-1){
            U x=low(t);
            z+=count<D-1>(m^x,(a|x)<<1);
        }
        return z;
    }
}

__device__ __forceinline__ U prefix(U m, U j) {
    U a=0;
    #pragma unroll
    for(int k=K;k>R;k--){
        U c=j%k;
        j/=k;
        U x=1u<<__fns(m,0,c+1);
        if (x&a) return 0;
        m^=x;
        a=(a|x)<<1;
    }
    if(j) return 0;
    return count<R>(m,a);
}

extern "C" __global__ void direct(const U *jobs,U *ways) {
    U m=jobs[blockIdx.x];
    U n=prefix(m,blockIdx.y*blockDim.x+threadIdx.x);
    #pragma unroll
    for(int s=16;s;s>>=1) n+=__shfl_down_sync(0xffffffffu,n,s);
    if((threadIdx.x&31)==0 && n) atomicAdd(ways+m,n);
}
