/* Four exact histograms of label events in one parity, through n=22.
 * Every call fixes the first two values.  No file I/O, C11.
 */
#include <stdint.h>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif

typedef uint32_t U;
typedef uint64_t L;
static inline U first(U bits){return bits & (0u-bits);}

static void build(U available, U conflicts, unsigned r, U *counts){
    U choices=available & ~conflicts;
    if(r==1){
        for(U h=choices;h;h&=h-1) ++counts[available ^ first(h)];
        return;
    }
    for(U h=choices;h;h&=h-1){
        U b=first(h);
        build(available ^ b,(conflicts | b)<<1,r-1,counts);
    }
}

/* Store the weight at the complement. A width w=2k here. */
API int build_weights(unsigned k,U a,U b,U *counts){
    if(k<2||k>11||a>=2*k||b>=2*k||a==b||b==a+1)return 1;
    U v=(1u<<(2*k))-1-(1u<<a)-(1u<<b);
    if(k==2) ++counts[v];
    else build(v,(1u<<(a+2))|(1u<<(b+1)),k-2,counts);
    return 0;
}

typedef struct {
    U mask,center,high,hole,spaced;
    const U *weights;
    L *freq[4];
} State;
static inline U extract(U x,U m){
#if defined(__BMI2__)
    return _pext_u32(x,m);
#else
    U v=0,t=1;
    for(;m;m&=m-1,t*=2)if(x & first(m))v|=t;
    return v;
#endif
}
static inline void leaf(U labels,U available,const State *w){
    U q=w->weights[w->hole ^ available];
    w->freq[0][(labels >> w->center) & w->mask]+=q;
    w->freq[1][labels & w->mask]+=q;
    w->freq[2][(labels >> w->high) & w->mask]+=q;
    w->freq[3][extract(labels,w->spaced)]+=q;
}
static void walk(U available, U conflicts, unsigned r, const State *w){
    U choices=available & ~conflicts;
    if(r==1){
        for(U h=choices;h;h&=h-1){
            U b=first(h);
            leaf(conflicts|b, available ^ b,w);
        }
        return;
    }
    for(U h=choices;h;h&=h-1){
        U b=first(h);
        walk(available ^ b,(conflicts | b)<<1,r-1,w);
    }
}

API int label_hist(unsigned n,U a,U b,const U *weights,L *freq){
    if(n<4||n>22||a>=n||b>=n||a==b||b==a+1)return 1;
    unsigned m=n/2;
    State w={0};
    w.mask=(1u<<m)-1;w.center=m-1;w.high=n-1;
    /* The index of a weight is the complement of the other parity
     * in [2k]_0. On odd widths it includes the extra top position. */
    w.hole=(1u<<(n+(n&1)))-1;
    for(unsigned j=0;j<m;++j)w.spaced|=1u<<(3*j);
    w.weights=weights;
    for(unsigned i=0;i<4;++i)w.freq[i]=freq+(i<<m);
    U v=(1u<<n)-1-(1u<<a)-(1u<<b);
    if(m==2)leaf((1u<<(a+1))|(1u<<b),v,&w);
    else walk(v,(1u<<(a+2))|(1u<<(b+1)),m-2,&w);
    return 0;
}
