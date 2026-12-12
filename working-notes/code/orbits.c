/* A second complete join, organized by spans and reflection orbits.
 * C11 with 64-bit pointers and unsigned __int128. No CUDA needed.
 */
#include <stdint.h>
#include <stdlib.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint32_t U;
typedef uint64_t W;
typedef unsigned __int128 Wide;
typedef struct { const W *p; U rows,cols; } Part;
typedef struct { U k,w,T,unused; Part pieces[10][27]; } Board;
typedef struct {
    W checked,fixed,orbits,represented;
    W count[2],lo[2],hi[2],bad;
} Result;
static U *address;
static U size;
static U flip[1<<12];

/* Record the number of earlier masks of identical weight by one linear scan.
 * In particular, the rank is never computed by a binomial formula here. */
API int prepare_orbits(U bits){
    if(bits>26 || bits<1) return 1;
    size=1u<<bits;
    free(address);
    address=malloc((size_t)size*sizeof(U));
    if(!address) return 2;
    U seen[27]={0};
    for(U m=0;m<size;m++) address[m]=seen[__builtin_popcount(m)]++;
    for(U j=0;j<4096;++j){
        U a=0;
        for(U b=0;b<12;++b)a=(a<<1)|((j>>b)&1u);
        flip[j]=a;
    }
    return 0;
}
static inline W reversed(W m, U w) {
    W a=(W)flip[m&4095]<<24|(W)flip[(m>>12)&4095]<<12|flip[m>>24];
    return a>>(36-w);
}
static inline W value_at(const Board *g,W m) {
    U k=g->k,w=g->w,T=g->T;
    U t=__builtin_popcount((U)m&((1u<<k)-1));
    U cut=k;
    if(t<=T) {
        W r=m;
        for(U i=0;i<T;i++) r-=r&-r;
        cut=__builtin_ctzll(r);
        t=T;
    }
    if(t>k/2 || cut>26) return 0;
    U x=(U)reversed(m,cut);
    U y=(U)((m-(1ull<<(w-1)))>>(cut+(t==T)));
    if(x>=size || y>=size) return 0;
    const Part *b=&g->pieces[t][cut];
    U i=address[x],j=address[y];
    if(i>=b->rows || j>=b->cols) return 0;
    return b->p[(W)i*b->cols+j];
}
static inline W complement_value(const Board *g, W m) {
    U k=g->k,w=g->w;
    W a=m<<(w-(64-__builtin_clzll(m)));
    /* Prefer the reflected mask to the forward one whenever it fits. */
    W b=reversed(m>>__builtin_ctzll(m),w);
    return value_at(g,(U)__builtin_popcount((U)b&((1u<<k)-1))<=k/2 ? b : a);
}
API int join_orbits(const Board *g,const Board *smaller,
                    const W *left,const W *right, U t,U cut,W begin,W end,
                    Result *z){
    if(end-begin>65536 || !address) return 1;
    U k=g->k,w=g->w;
    const Part *block=&g->pieces[t][cut];
    Wide accum[2]={0,0};
    U i=(U)(begin/block->cols),j=begin%block->cols;
    for(W a=begin;a<end;++a){
        W m=left[i]|right[j];
        W v=block->p[a];
        if(++j==block->cols){j=0;++i;}
        U empty=__builtin_ctzll(m);
        W r=reversed(m,w)<<empty;
        if((U)__builtin_popcount((U)r&((1u<<k)-1))<=k/2){
            ++z->checked;
            if(v!=value_at(g,r)){z->bad=m;return 2;}
            if(r<m)continue;
        }
        U mult=m==r?1:2;
        z->fixed+=(m==r);
        ++z->orbits;
        z->represented+=mult;
        for(U d=0;d<2;d++){
            const Board *h=d?smaller:g;
            if(!h)continue;
            U n=2*k-d;
            W all=(1ull<<n)-1;
            for(U shift=w-n;shift<=empty;shift++){
                W q=all^(m>>shift);
                W b=complement_value(h,q);
                if(!b){z->bad=q;return 3;}
                accum[d]+=(Wide)mult*v*b;
                z->count[d]+=mult;
            }
        }
    }
    for(U d=0;d<2;d++){
        z->lo[d]=(W)accum[d];
        z->hi[d]=(W)(accum[d]>>64);
    }
    return 0;
}
