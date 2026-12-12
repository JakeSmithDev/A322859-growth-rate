// Score multiplicity counts by coarsening a partition into equal-score blocks.
// K,WID,NP and expand_moments are supplied by spectrum.py. All arithmetic is
// in the unsigned ring mod 2^64 unless a division is explicitly checked.
using U=unsigned;
using W=unsigned long long;
__device__ __forceinline__ void add_term(W *row, W val){
    constexpr U END=1u<<(K-1);
    #pragma unroll
    for(int step=16;step;step>>=1)
        if(END>(U)step)val+=__shfl_down_sync(0xffffffffu,val,step);
    if((threadIdx.x&(min(32u,END)-1))==0)atomicAdd(row,val);
}

extern "C" __global__ void sums(const U *sets,U first,U n,U pitch,W *out){
    constexpr U END=1u<<(K-1);
    U th=blockDim.x*blockIdx.x+threadIdx.x;
    U y=th/END;
    // In the last partial block x=0 contributes zero to every moment.
    U u=2*(th%END)+1;
    U x=y<n?sets[first+y]:0;
    W wt=K+1-(32-__clz(u));
    if((K-__popc(u))&1)wt=-wt;
    U counts[K+1]={};
    #pragma unroll
    for(int i=0;i<WID+K-1;++i){
        int d=i-(K-1);
        U v=d<0?(x<<(-d)):(x>>d);
        U c=__popc(v&u);
        #pragma unroll
        for(int j=1;j<=K;++j)counts[j]+=(j==c);
    }
    W *row=out+(y<n?first+y:0);
    // INSERT MOMENTS
}

__device__ __forceinline__ U norm(U x) {
    x>>=__ffs(x)-1;
    return min(x,__brev(x)>>__clz(x));
}
extern "C" __global__ void lift(const U *rank,const W *src,U pitch,W *dst,U span){
    U y=blockIdx.x*blockDim.x+threadIdx.x;
    if(y>=span)return;
    U x=2*y+1;
    U i=rank[norm(x)>>1];
    U j=y?rank[norm(y)>>1]:0;
    const W *p=src+(W)blockIdx.y*pitch;
    dst[(W)blockIdx.y*span+y]=p[i]-p[j];
}
extern "C" __global__ void difference(W *arr,U span,U m){
    U y=blockIdx.x*blockDim.x+threadIdx.x;
    if(y>=span/2)return;
    U idx=(y&(m-1))+2*(y&~(m-1));
    W *row=arr+(W)blockIdx.y*span;
    row[idx+m]-=row[idx];
}
extern "C" __global__ void gather_profiles(const U *words,U n,const W *src,U span,W *dst){
    U y=blockIdx.x*blockDim.x+threadIdx.x;
    if(y<n)dst[(W)blockIdx.y*n+y]=src[(W)blockIdx.y*span+(words[y]>>1)];
}
