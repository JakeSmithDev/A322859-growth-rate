/* Independent nonnegative check of individual F(S), C11, 64-bit.
   Use h=x+s where s=k-1-j is the reversed position. The shift from
   x-j is constant. Both halves store these same original labels.
*/
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint32_t U;
typedef uint64_t W;
typedef struct {
    U *count;
    U low,mask;
} Window;

static inline U firstbit(U m){return m & (0u-m);}
static inline U relevant(Window *w,W labels){return (U)(labels>>w->low) & w->mask;}

static void first_half(const unsigned char *x,U slots,W labels,Window *w){
    unsigned a=*x;
    U avail=slots&~(U)(labels>>a);
    if(!(slots&(slots-1))){
        if(avail) ++w->count[relevant(w,labels|((W)avail<<a))];
        return;
    }
    while(avail){
        U b=firstbit(avail);
        first_half(x+1,slots^b,labels|((W)b<<a),w);
        avail^=b;
    }
}
static W last_half(const unsigned char *x,U slots,W labels,Window *w){
    unsigned a=*x;
    U avail=slots&~(U)(labels>>a);
    if(!(slots&(slots-1))){
        if(!avail) return 0;
        return w->count[w->mask^relevant(w,labels|((W)avail<<a))];
    }
    W sum=0;
    while(avail){
        U b=firstbit(avail);
        sum+=last_half(x-1,slots^b,labels|((W)b<<a),w);
        avail^=b;
    }
    return sum;
}

API W check_orderings(const unsigned char *x,unsigned k,unsigned t,
                       const U *choices,unsigned n){
    if(k<2 || k>18 || !t || t>=k || t>10 || x[k-1]+k>64) return 0;
    Window w;
    w.count=malloc(sizeof(U)<<(k-1));
    if(!w.count) return 0;
    W total=0;
    for(unsigned a=0;a<n;++a){
        U L=choices[a],R=((1u<<k)-1)^L;
        unsigned low=x[t]+__builtin_ctz(R);
        unsigned high=x[t-1]+31-__builtin_clz(L);
        unsigned h=high>=low?high+1-low:0;
        w.low=low;
        w.mask=(1u<<h)-1;
        memset(w.count,0,sizeof(U)<<h);
        first_half(x,L,0,&w);
        /* Subset sums. Right mask r may use every left mask in ~r. */
        for(U bit=1;bit<=w.mask;bit*=2){
            for(U start=0;start<=w.mask;start+=bit*2){
                for(U j=0;j<bit;++j)
                    w.count[start+bit+j]+=w.count[start+j];
            }
        }
        total+=last_half(x+k-1,R,0,&w);
    }
    free(w.count);
    return total;
}
