// Unrestricted orderings, partitioned by score multiplicities.
// K=1..13 for the full range. Each active label's multiplicity at a
// potential value is stored as 4 binary planes, shifted at each row.
using U=unsigned;
#if K>=13
using Count=unsigned long long;
#else
using Count=unsigned;
#endif
struct State{
    U one,two,four,eight,code;
    __device__ __forceinline__ U inc(U b,const int *steps) const {
        U j=(!!(one&b))+2*!!(two&b)+4*!!(four&b)+8*!!(eight&b);
        return code+steps[j];
    }
    __device__ __forceinline__ State next(U b,const int *steps) const {
        U c=one&b, d=two&c, e=four&d;
        return {(one^b)<<1,(two^c)<<1,(four^d)<<1,(eight^e)<<1,inc(b,steps)};
    }
};

template<int D> __device__ __forceinline__ void visit(U m,State s,U *hist,const int *steps){
    if constexpr(D==1) {
        atomicAdd(hist+DUP*s.inc(m,steps),1u);
    } else {
        for(U t=m;t;t&=t-1){
            U b=t&-t;
            visit<D-1>(m^b,s.next(b,steps),hist,steps);
        }
    }
}

extern "C" __global__ void defects(const U *jobs, Count *out, const int *delta, U prefixes) {
    __shared__ U hist[BINS*DUP];
    __shared__ int steps[16];
    U tid=threadIdx.x;
    if(tid<16) steps[tid]=delta[tid];
    for(U i=tid;i<BINS*DUP;i+=blockDim.x)hist[i]=0;
    __syncthreads();
    for(U j=blockIdx.y*blockDim.x+tid;j<prefixes;j+=gridDim.y*blockDim.x){
        U m=jobs[blockIdx.x], z=j;
        State s={};
        #pragma unroll
        for (U l=K;l>R;--l){
            U b=1u<<__fns(m,0,z%l+1);
            z/=l;
            s=s.next(b,steps);
            m^=b;
        }
        visit<R>(m,s,hist+(tid&(DUP-1)),steps);
    }
    __syncthreads();
    for (U j=tid;j<BINS;j+=blockDim.x){
        U v=0;
        #pragma unroll
        for(U b=0;b<DUP;b++)v+=hist[j*DUP+b];
        if(v)atomicAdd(out+BINS*blockIdx.x+j,(Count)v);
    }
}
