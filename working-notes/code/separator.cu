// Score cut for (52a,b). Tables use 2^K slot positions per value prefix.
// The lower K-w slots (before reflection) are inactive for w<K.
// All DP entries and all balanced digit expansions are exact.
using U=unsigned;
using W=unsigned long long;
using Byte=signed char;

template<bool reverse>
__device__ __forceinline__ void advance(const W *__restrict__ prev,
    W *__restrict__ next,const U *__restrict__ prefix,int w) {
    U row=blockIdx.y;
    U slot=blockIdx.x*blockDim.x+threadIdx.x;
    int r=min(w,K);
    if(slot>=(1u<<r))return;
    U x=prefix[row];
    W v;
    if(w<=K){
        const W *p=prev+(row<<(w-1));
        U fresh=reverse?(1u<<(w-1)):1u;
        U old=reverse?(slot&(fresh-1)):(slot>>1);
        v=p[old];
        if(slot&fresh){
            v*=x&1;
        }else{
            U available=slot&(reverse?(__brev(x)>>(32-w)):x);
            #pragma unroll
            for(int j=0;j<K;j++){
                U b=1u<<j;
                if(available&b)v+=p[reverse?(slot^b):((slot^b)>>1)];
            }
        }
    }else{
        const W *p=prev+(row<<K);
        v=p[slot];
        U mask=x>>(w-K);
        U available=slot&(reverse?(__brev(mask)>>(32-K)):mask);
        #pragma unroll
        for(int j=0;j<K;j++){
            U b=1u<<j;
            if(available&b)v+=p[slot^b];
        }
    }
    next[(row<<r)+slot]=v;
}
extern "C" __global__ void advanceL(const W *p,W *d,const U *x,int w){
    advance<false>(p,d,x,w);
}
extern "C" __global__ void advanceR(const W *p,W *d,const U *x,int w){
    advance<true>(p,d,x,w);
}

// Zero padding is marked by an out-of-range slot index.
extern "C" __global__ void convert(const W *__restrict__ dp,
    const U *slots,U pitch,U digit,Byte *__restrict__ data,U *excess) {
    U row=blockIdx.y;
    U col=blockIdx.x*blockDim.x+threadIdx.x;
    if(col>=pitch)return;
    U i=slots[col];
    W val=i<(1u<<K)?dp[(row<<K)+i]:0;
    #pragma unroll
    for(U h=0;h<9;h++){
        if(h<digit){
            int lo=int(val&255);
            int carry=lo>=128;
            data[(row+h*gridDim.y)*pitch+col]=Byte(lo-256*carry);
            val=(val>>8)+carry;
        }
    }
    if(val)atomicExch(excess,1u);
}

// Accumulate the signed matrix products in Z/(2^128). Each q itself fits.
extern "C" __global__ void combine(const int *__restrict__ src,ulonglong2 *__restrict__ out,
                                  U rows,U cols,U l,U r){
    U i=blockIdx.x*blockDim.x+threadIdx.x;
    if(i>=rows*cols)return;
    U x=i/cols,y=i-x*cols;
    ulonglong2 q=out[i];
    for(U a=0;a<l;a++){
        for(U b=0;b<r && a+b<16;b++){
            int z=src[((a*rows+x)*r+b)*cols+y];
            U h=8*(a+b);
            W v=W(z);
            W lo=h<64?(v<<h):0;
            W hi=h>=64?(v<<(h-64)):(h?(((z<0?~0ull:0ull)<<h)|(v>>(64-h))):(z<0?~0ull:0ull));
            q.x+=lo;
            q.y+=hi+(q.x<lo);
        }
    }
    out[i]=q;
}

// Independent sample check using (52a) directly with all 2^K slot masks.
// No short updates, translation shortcut, score split or matrix products.
__device__ __forceinline__ ulonglong2 plus128(ulonglong2 a,ulonglong2 b){
    a.x+=b.x;
    a.y+=b.y+(a.x<b.x);
    return a;
}
extern "C" __global__ void reference(const W *sets,ulonglong2 *out,U n,int l){
    U thread=blockDim.x*blockIdx.x+threadIdx.x;
    U y=thread>>K;
    U u=thread&((1u<<K)-1);
    W x=y<n?sets[y]:0;
    ulonglong2 e[K+1];
    e[0]=make_ulonglong2(1,0);
    #pragma unroll
    for(int j=1;j<=K;j++)e[j]=make_ulonglong2(0,0);
    for(int d=1-K;d<=2*K-1;d++){
        U available=d<0?(U(x)<<(-d)):U(x>>d);
        W c=__popc(u&available);
        #pragma unroll
        for(int j=K;j>0;j--){
            ulonglong2 v=e[j-1];
            v.y=v.y*c+__umul64hi(v.x,c);
            v.x*=c;
            e[j]=plus128(e[j],v);
        }
    }
    // For l=K-1 the last slot may not participate.
    ulonglong2 v=l==K?e[K]:((u>>(K-1))?make_ulonglong2(0,0):e[K-1]);
    if((l-__popc(u))&1){
        v.x=0-v.x;
        v.y=0-v.y-(v.x!=0);
    }
    constexpr U lanes=K<5?(1u<<K):32u;
    #pragma unroll
    for(U step=lanes/2;step;step>>=1){
        ulonglong2 r=make_ulonglong2(__shfl_down_sync(0xffffffffu,v.x,step),
                                    __shfl_down_sync(0xffffffffu,v.y,step));
        v=plus128(v,r);
    }
    if(y<n && !(u&(lanes-1)))out[thread/lanes]=v;
}

// Sum reference partials modulo 2^128 in one block for each input mask.
extern "C" __global__ void collapse(const ulonglong2 *src,ulonglong2 *out,U count){
    __shared__ ulonglong2 p[256];
    U t=threadIdx.x;
    const ulonglong2 *row=src+blockIdx.x*count;
    ulonglong2 v=make_ulonglong2(0,0);
    for(U i=t;i<count;i+=256)v=plus128(v,row[i]);
    p[t]=v;
    __syncthreads();
    for(U step=128;step;step>>=1){
        if(t<step)p[t]=plus128(p[t],p[t+step]);
        __syncthreads();
    }
    if(t==0)out[blockIdx.x]=p[0];
}
