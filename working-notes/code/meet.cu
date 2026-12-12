// Inclusion-exclusion over score labels crossing a vertical cut.
// All cell counts use unsigned integers. The GEMM inputs are balanced bytes.
using U=unsigned;
using W=unsigned long long;
using Byte=signed char;

__device__ __forceinline__ U lowest(U w) { return w & (0u-w); }

// For any j required labels, the sum of their j least indices is at
// least the sum of the j least slots plus 0+...+(j-1).
__device__ __forceinline__ bool possible(U p,U slots) {
    int extra=0,j=0;
    while(p){
        if (!slots) return false;
        extra+=__ffs(p)-__ffs(slots)-j;
        if(extra<0) return false;
        ++j;
        p&=p-1;
        slots&=slots-1;
    }
    return true;
}

extern "C" __global__ void allowed(const uint2 *pairs,U h,U size,unsigned char *out) {
    U i=blockDim.x*blockIdx.x+threadIdx.x;
    if(i>=size) return;
    uint2 uv=pairs[i>>h];
    U p=i&((1u<<h)-1);
    U r=h ? __brev(p)>>(32-h) : 0;
    out[i]=possible(p,uv.x>>(__ffs(uv.x)-1)) && possible(r,uv.y>>(__ffs(uv.y)-1));
}

// Assign distances in decreasing order. 'used' is a mask of occupied
// labels at the current distance, translated into slot coordinates.
template<int D> __device__ __forceinline__ void visit(U slots,U ds,int d,U used,
                                                       U *row,U lo,U mask){
    if constexpr(D==1){
        if(!(slots&used)){
            U idx=(((used|slots)<<d)>>lo)&mask;
#ifdef PACKED_PROFILE
            // Only used when N <= 8. No pair of bins can sum above 8!.
            atomicAdd(row+(idx>>1),1u<<((idx&1)*16));
#else
            atomicAdd(row+idx,1u);
#endif
        }
    } else {
        ds^=1u<<d;
        int next=31-__clz(ds);
        for(U a=slots&~used;a;a&=a-1){
            U x=lowest(a);
            visit<D-1>(slots^x,ds,next,(used|x)<<(d-next),row,lo,mask);
        }
    }
}

template<int N,int R> __device__ __forceinline__ void prefix(
     U slots,U ds,U rank,U *row,U lo,U mask){
    int d=31-__clz(ds);
    U used=0;
    #pragma unroll
    for(int j=N;j>R;--j){
        U i=rank%j;
        rank/=j;
        U x=1u<<__fns(slots,0,i+1);
        if (x&used) return;
        slots^=x;
        ds^=1u<<d;
        int next=31-__clz(ds);
        used=(used|x)<<(d-next);
        d=next;
    }
    visit<R>(slots,ds,d,used,row,lo,mask);
}

template<int N> __device__ __forceinline__ void histogram(
        U *out,const U *sets,const uint2 *pairs,U nsets,U h,U nr,U side) {
    constexpr int R=N<5?1:(N==5?2:(N<=7?3:5));
    constexpr int P=[]() constexpr {int p=1;for(int j=N;j>R;--j)p*=j;return p;}();
    constexpr int T=P<=1?1:(P<=4?4:(P<=16?16:(P<=64?32:(P<=256?64:128))));
    U tid=blockIdx.x*blockDim.x+threadIdx.x;
    U row=tid/T;
    if(row>=nr) return;
    U pair=row/nsets;
    U ds=sets[row%nsets];
    U slots=side ? pairs[pair].y : pairs[pair].x;
    U lo=__ffs(slots)-1;
    U bits=h;
#ifdef PACKED_PROFILE
    if(bits) --bits;
#endif
    for(U j=(tid%T);j<P;j+=T)
        prefix<N,R>(slots,ds,j,out+((W)row<<bits),lo,(1u<<h)-1);
}

#define HIST(N) extern "C" __global__ void hist##N(U *out,const U *sets, \
   const uint2 *pairs,U nsets,U h,U nr,U side) { \
   histogram<N>(out,sets,pairs,nsets,h,nr,side); }
HIST(1) HIST(2) HIST(3) HIST(4) HIST(5) HIST(6)
HIST(7) HIST(8) HIST(9) HIST(10) HIST(11) HIST(12)

// Superset zeta transforms. Each 2048-cell tile can contain independent
// shorter rows since the row length is a power of two.
extern "C" __global__ void zeta(U *data,U size,U bits) {
    __shared__ U sh[2048];
    U i=threadIdx.x, offset=2048*blockIdx.x;
    #pragma unroll
    for(U j=i;j<2048;j+=256)
        sh[j]=(offset+j<size?data[offset+j]:0);
    for(U b=0;b<bits;++b){
        __syncthreads();
        U bit=1u<<b;
        #pragma unroll
        for(U j=i;j<1024;j+=256) {
            U p=(j& (bit-1)) + 2*(j&~(bit-1));
            sh[p]+=sh[p+bit];
        }
    }
    __syncthreads();
    #pragma unroll
    for(U j=i;j<2048;j+=256)
        if(offset+j<size) data[offset+j]=sh[j];
}

template<int H> __device__ __forceinline__ void high(U *data, U size){
    constexpr U D=1u<<H;
    U i=threadIdx.x+blockIdx.x*blockDim.x;
    if(i>=size/D) return;
    U *p=data+((i>>11)<<(11+H))+(i&2047);
    U m[D];
    #pragma unroll
    for(int j=0;j<D;++j) m[j]=p[j*2048];
    #pragma unroll
    for(int b=0;b<H;++b){
        #pragma unroll
        for(int j=0;j<D;++j)
            if(!(j&(1<<b))) m[j]+=m[j+(1<<b)];
    }
    #pragma unroll
    for(int j=0;j<D;++j) p[j*2048]=m[j];
}
#define HZ(N) extern "C" __global__ void upper##N(U *p,U size) {high<N>(p,size);}
HZ(1) HZ(2) HZ(3) HZ(4) HZ(5) HZ(6) HZ(7)

// index contains (local slot pair id << h) | P. On the right, the
// reversal pairs the two indices whose original labels would coincide.
extern "C" __global__ void gather(const U *data,const U *index,U nindex,
       U h,U nsets,U side,U rowstride,U offset,W digitstride,U ndig,Byte *out,U *overflow) {
    U col=threadIdx.x+blockIdx.x*blockDim.x;
    U row=blockIdx.y;
    if(col>=nindex || row>=nsets) return;
    U v=index[col], p=v&((1u<<h)-1);
    U a=(side&&h)?(__brev(p)>>(32-h)):p;
    U val=data[(((W)(v>>h)*nsets+row)<<h)+a];
    int sign=(!side && (__popc(p)&1))?-1:1;
    Byte *q=out+(W)row*rowstride+offset+col;
    for(U j=0;j<ndig;++j){
        U carry=(val+127)/255u;
        q[(W)j*digitstride]=sign*((int)val-255*(int)carry);
        val=carry;
    }
    if (val) atomicExch(overflow,1u);
}

extern "C" __global__ void accumulate(W *dest,const int *src,U size,W scale) {
    U i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i<size) dest[i]+=(W)src[i]*scale;
}
