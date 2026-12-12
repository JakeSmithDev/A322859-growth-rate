/* Exact integer cross-checks for fixed slopes other than (2,1).
 * Requires a 64-bit C compiler with unsigned __int128.
 */
#include <stdint.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint32_t U;
typedef uint64_t W;
typedef unsigned __int128 Big;

static inline U mirror(U x) {
    x=((x&0x55555555u)<<1)|((x>>1)&0x55555555u);
    x=((x&0x33333333u)<<2)|((x>>2)&0x33333333u);
    x=((x&0x0f0f0f0fu)<<4)|((x>>4)&0x0f0f0f0fu);
    return __builtin_bswap32(x);
}

static inline U canonical(U x){
    x >>= __builtin_ctz(x);
    U y=mirror(x)>>__builtin_clz(x);
    return x<y?x:y;
}

static U count_orders(U left, U ban, U v){
    U choices=left&~ban;
    U total=0;
    if((left&(left-1))==0)return choices!=0;
    while(choices){
        U x=choices&(-choices);
        choices^=x;
        total+=count_orders(left^x,(ban|x)<<v,v);
    }
    return total;
}

/* The table only needs odd masks, at index mask >> 1. Each is computed
 * once if it is the smaller of its two span orientations. */
API void base_table(U v,U k,U lo,U hi,U *base){
    for(U i=lo;i<hi;i++){
        U x=(i<<1)|1;
        if((U)__builtin_popcount(x)==k && canonical(x)==x)base[i]=count_orders(x,0,v);
    }
}

API void expand_table(U k,U lo,U hi,const U *base,W *z){
    for(U x=lo;x<hi;x++)
        z[x]=(U)__builtin_popcount(x)==k?base[canonical(x)>>1]:0;
}

/* In-place subset sums. First group bits that fit entirely in a worker's
 * interval. Subsequent calls use disjoint destination halves. */
API void first_bits(U bits,U lo,U hi,W *z){
    U block=1u<<bits;
    for(U j=lo;j<hi;j+=block)
        for(U b=1;b<block;b<<=1)
            for(U m=j;m<j+block;m+=2*b)
                for(U i=0;i<b;i++)z[m+i+b]+=z[m+i];
}

API void one_bit(U bit,U lo,U hi,W *z){
    U b=1u<<bit;
    for(U i=lo;i<hi;){
        U m=(i&(b-1))+((i&~(b-1))<<1);
        U len=b-(i&(b-1));
        if(len>hi-i)len=hi-i;
        for(U j=0;j<len;j++)z[m+j+b]+=z[m+j];
        i+=len;
    }
}

API void sieve(U n,U q,U r,U lo,U hi,const W *zk,const W *zk1,W *out){
    Big a=0;
    for(U x=lo;x<hi;x++){
        Big u=1;
        for(U i=0;i<q;i++)u*=zk[x];
        for(U i=0;i<r;i++)u*=zk1[x];
        if((n-__builtin_popcount(x))&1)a-=u;
        else a+=u;
    }
    out[0]=(W)a;
    out[1]=(W)(a>>64);
}
