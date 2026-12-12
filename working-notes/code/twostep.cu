// Integer multiples of displacement (2,2), without reducing the pair.
using U=unsigned;
using W=unsigned long long;
extern "C" __global__ void slots(const U *sets,W *out,U n) {
    constexpr U END=1u<<(K-1);
    U t=blockDim.x*blockIdx.x+threadIdx.x;
    U i=t/END;
    U x=i<n?sets[i]:0;
    U u=2*(t%END)+1;
    U stencil=0;
    #pragma unroll
    for(int j=0;j<K;++j)stencil|=(u&(1u<<j))<<j;
    W e[K+1]={1};
    #pragma unroll
    for(int d=2-2*K;d<WID;++d){
        U c=__popc(stencil&(d<0?x<<(-d):x>>d));
        #pragma unroll
        for(int h=K;h>=1;--h)e[h]+=e[h-1]*c;
    }
    W total=e[K]*(K+1-(32-__clz(u)));
    if((K-__popc(u))&1)total=-total;
    #pragma unroll
    for(int j=16;j;j/=2)
        if(END>(U)j)total+=__shfl_down_sync(0xffffffffu,total,j);
    if(i<n && (threadIdx.x&(min(END,32u)-1))==0)atomicAdd(out+i,total);
}
