/* Sign-free positive combination (as in spot.c), with marks and moments.
 * Values go in reversed slots s=k-1-j, label x+s, statistic (k-1-2s)x.
 * C11. Called only for 4 <= n <= 22 and 2 <= k <= 11.
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint32_t Mask;
typedef uint64_t Bits;
typedef int64_t Int;
typedef struct { Int many,first,line,a,b,c,d; } Hist;
typedef struct { Int many,first,last,both,line,a,b,c,d,sumx; } Record;
typedef struct {
    int n,k,lo;
    Mask mask;
    Bits target;
    Hist *h;
    Record *r;
} State;

static inline int slope(int k,Mask b){return k-1-2*__builtin_ctz(b);}
static inline Mask index_for(State *w,Bits labels){
    return (Mask)(labels>>w->lo)&w->mask;
}
static void lower_part(State *w,const int *values,Mask slots,Bits used,
                       Int val,int first){
    int x=*values;
    Mask choices=slots&~(Mask)(used>>x);
    for(Mask q=choices;q;q&=q-1){
        Mask b=q&-q;
        int mark=first || (x==0 && b==(1u<<(w->k-1)));
        Int t=val+x*slope(w->k,b);
        Bits h=used|((Bits)b<<x);
        if(slots!=b){
            lower_part(w,values+1,slots^b,h,t,mark);
            continue;
        }
        Hist *p=&w->h[index_for(w,h)];
        ++p->many;p->first+=mark;p->line+=!!(h&w->target);
        p->a+=t;p->b+=t*t;p->c+=t*t*t;p->d+=t*t*t*t;
    }
}
static void upper_part(State *w,const int *values,Mask slots,Bits used,
                       Int val,int last){
    int x=*values;
    Mask choices=slots&~(Mask)(used>>x);
    for(Mask q=choices;q;q&=q-1){
        Mask b=q&-q;
        int mark=last || (x==w->n-1 && b==1);
        Int t=val+x*slope(w->k,b);
        Bits h=used|((Bits)b<<x);
        if(slots!=b){
            upper_part(w,values-1,slots^b,h,t,mark);
            continue;
        }
        Hist *p=&w->h[w->mask^index_for(w,h)];
        if(!p->many) continue;
        Record *r=w->r;
        r->many+=p->many;r->first+=p->first;
        r->last+=mark*p->many;r->both+=mark*p->first;
        r->line+=(h&w->target)?p->many:p->line;
        Int t2=t*t,t3=t2*t;
        r->a+=p->a+t*p->many;
        r->b+=p->b+2*t*p->a+t2*p->many;
        r->c+=p->c+3*t*p->b+3*t2*p->a+t3*p->many;
        r->d+=p->d+4*t*p->c+6*t2*p->b+4*t3*p->a+t2*t2*p->many;
    }
}
static inline void extend(Hist *a,const Hist *b){
    a->many+=b->many;a->first+=b->first;a->line+=b->line;
    a->a+=b->a;a->b+=b->b;a->c+=b->c;a->d+=b->d;
}
API int moments(int n,int k,int desired,const Mask *sets,int nsets,
                const Mask *splits,int nsplits,Record *results){
    if(k<2||k>11||n>22||n<4||desired<0||desired>=n)return 1;
    State w={0};
    w.n=n;w.k=k;w.target=(Bits)1<<(k-1+desired);
    w.h=malloc(sizeof(Hist)<<(k-1));
    if(!w.h)return 2;
    int a[11],t=k/2;
    for(int j=0;j<nsets;j++){
        w.r=&results[j];
        memset(w.r,0,sizeof(Record));
        if(__builtin_popcount(sets[j])!=k || sets[j]>=(1u<<n)){free(w.h);return 3;}
        Mask x=sets[j];
        for(int i=0;i<k;++i){
            a[i]=__builtin_ctz(x);
            w.r->sumx+=a[i];
            x&=x-1;
        }
        for(int b=0;b<nsplits;b++){
            Mask L=splits[b],R=((1u<<k)-1)^L;
            int low=a[t]+__builtin_ctz(R), high=a[t-1]+31-__builtin_clz(L);
            int h=high>=low?high+1-low:0;
            w.lo=low;w.mask=(1u<<h)-1;
            memset(w.h,0,sizeof(Hist)<<h);
            lower_part(&w,a,L,0,0,0);
            for(Mask bit=1;bit<=w.mask;bit*=2){
                for(Mask base=0;base<=w.mask;base+=2*bit)
                    for(Mask z=base;z<base+bit;z++)extend(&w.h[z+bit],&w.h[z]);
            }
            upper_part(&w,a+k-1,R,0,0,0);
        }
    }
    free(w.h);
    return 0;
}
