/* Optional faster, separate join implementation. C11 on GCC/Clang, 64-bit.
 * Compile as a shared library. Block results have an explicit 128-bit bound.
 */
#include <stdint.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
typedef unsigned __int128 Wide;
typedef struct {
    const U *at;
    uint32_t nrows,ncols;
} Table;
typedef struct {
    uint32_t k,width,T,pad;
    Table tab[10][32];
} Side;

static inline U reverse64(U v) {
    v=((v&0x5555555555555555ull)<<1)|((v>>1)&0x5555555555555555ull);
    v=((v&0x3333333333333333ull)<<2)|((v>>2)&0x3333333333333333ull);
    v=((v&0x0f0f0f0f0f0f0f0full)<<4)|((v>>4)&0x0f0f0f0f0f0f0f0full);
    return __builtin_bswap64(v);
}
#define CHUNK 14
#define LEN (1u<<CHUNK)
static uint32_t ranklo[LEN],rankhi[CHUNK+1][LEN];
static uint32_t choose[2*CHUNK+1][2*CHUNK+1];

API void build_ranks(void) {
    for(int i=0;i<=2*CHUNK;i++){
        choose[i][0]=choose[i][i]=1;
        for(int j=1;j<i;j++)
            choose[i][j]=choose[i-1][j]+choose[i-1][j-1];
    }
    for(uint32_t x=1;x<LEN;x++){
        uint32_t h=31-__builtin_clz(x), y=x^(1u<<h), t=__builtin_popcount(x);
        ranklo[x]=ranklo[y]+choose[h][t];
        for(uint32_t j=0;j<=CHUNK;j++)
            rankhi[j][x]=rankhi[j][y]+choose[h+CHUNK][t+j];
    }
}

static inline uint32_t rank_mask(U v) {
    uint32_t x=(uint32_t)v&(LEN-1);
    return ranklo[x]+rankhi[__builtin_popcount(x)][v>>CHUNK];
}

static inline U lookup(const Side *g,U m){
    unsigned k=g->k,w=g->width,T=g->T;
    U f=m<<(w-64+__builtin_clzll(m));
    U b=reverse64(m)>>(64-w-__builtin_ctzll(m));
    U z=(1ull<<k)-1;
    unsigned t=__builtin_popcountll(f&z);
    if(t>k/2){ U tmp=f;f=b;b=tmp;t=__builtin_popcountll(f&z); }
    unsigned c=k;
    if(t<=T){
        U x=f;
        for(unsigned j=0;j<T;j++) x&=x-1;
        c=__builtin_ctzll(x);
        t=T;
    }
    if(t>k/2 || c>=28 || w-c>=28) return 0;
    U left=b>>(w-c+__builtin_ctzll(f));
    U right=(f^(1ull<<(w-1)))>>c;
    if(t==T) right>>=1;
    unsigned i=rank_mask(left), j=rank_mask(right);
    const Table *a=&g->tab[t][c];
    return i>=a->nrows || j>=a->ncols ? 0 : a->at[(U)i*a->ncols+j];
}

API U check_one(const Side *g,U m){return lookup(g,m);}

API int combine_sets(const Side *a,const Side *b,unsigned n,
                     unsigned lowbits,unsigned begin,unsigned end,
                     const uint32_t *low,const uint32_t *starts,U *results) {
    /* One result per high part, split into two base-2^64 digits. */
    const U all=(1ull<<n)-1;
    for(unsigned h=begin;h<end;h++){
        int need=(int)a->k-__builtin_popcount(h);
        Wide subtotal=0;
        if(need>=0 && (unsigned)need<=lowbits){
            for(unsigned i=starts[need];i<starts[need+1];i++){
                U m=((U)h<<lowbits)|low[i];
                U x=lookup(a,m);
                U y=lookup(b,all^m);
                if(x==0 || y==0) return 1;
                subtotal+=(Wide)x*y;
            }
        }
        results[2*h]=(U)subtotal;
        results[2*h+1]=(U)(subtotal>>64);
    }
    return 0;
}
