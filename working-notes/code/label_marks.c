/* C11. Counts vacancy tests in a parity class at n=2k. Reversed slots.
 * Sets sorted lexicographically share a lower half. Use a single table
 * of sixteen counts per overlap mask. All arithmetic is nonnegative.
 */
#include <stdint.h>
#include <string.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint32_t U;
typedef unsigned char Byte;
typedef struct {uint16_t a[16];} Count;
typedef struct {U a[16];} Output;
typedef struct {Count *count;const U *forbidden;U low,mask;} State;
static inline U first(U x){return x&(0u-x);}
static inline U index_for(const State *w,U labels){
    return (labels>>w->low)&w->mask;
}
static void lower(const State *w,const Byte *x,U slots,U used){
    U choices=slots&~(used>>*x);
    if(!(slots&(slots-1))){
        if(!choices)return;
        used|=choices<<*x;
        Count *c=&w->count[index_for(w,used)];
        for(int i=0;i<16;++i)c->a[i]+=!(w->forbidden[i]&used);
        return;
    }
    for(U h=choices;h;h&=h-1){
        U b=first(h);
        lower(w,x+1,slots^b,used|(b<<*x));
    }
}
static void upper(const State *w,const Byte *x,U slots,U used,Output *r){
    U choices=slots&~(used>>*x);
    if(!(slots&(slots-1))){
        if(!choices)return;
        used|=choices<<*x;
        const Count *c=&w->count[w->mask^index_for(w,used)];
        for(int i=0;i<16;++i)r->a[i]+=(w->forbidden[i]&used)?0:c->a[i];
        return;
    }
    for(U h=choices;h;h&=h-1){
        U b=first(h);
        upper(w,x-1,slots^b,used|(b<<*x),r);
    }
}
static inline void add(Count *to,const Count *from){
    for(int i=0;i<16;++i)to->a[i]+=from->a[i];
}
API int label_marks(U k,U t,const Byte *x,U rows,const U *splits,U nsplit,
                    const U *tests,Output *out){
    if(k<2||k>11||!t||t>=k||t>8||tests[0])return 1;
    for(U b=0;b<nsplit;++b)
        if(splits[b]>=(1u<<k)||__builtin_popcount(splits[b])!=(int)t)return 2;
    for(U i=0;i<rows;++i){
        const Byte *v=x+i*k;
        if(v[k-1]>=2*k)return 3;
        for(U j=1;j<k;++j)if(v[j-1]>=v[j])return 4;
    }
    Count table[1024];
    State w={table,tests,0,0};
    memset(out,0,rows*sizeof(Output));
    for(U a=0,b;a<rows;a=b){
        const Byte *v=x+a*k;
        b=a+1;
        while(b<rows&&!memcmp(v,x+b*k,t))++b;
        for(U s=0;s<nsplit;++s){
            U L=splits[s],R=((1u<<k)-1)^L;
            w.low=v[t-1]+1u+__builtin_ctz(R);
            U high=v[t-1]+31u-__builtin_clz(L);
            U width=high>=w.low?high+1u-w.low:0;
            w.mask=(1u<<width)-1u;
            memset(table,0,sizeof(Count)<<width);
            lower(&w,v,L,0);
            for(U bit=1;bit<=w.mask;bit*=2)
                for(U start=0;start<=w.mask;start+=2*bit)
                    for(U i=start;i<start+bit;i++)add(&table[i+bit],&table[i]);
            for(U j=a;j<b;++j)upper(&w,x+(j+1)*k-1,R,0,&out[j]);
        }
    }
    return 0;
}
