/* Exact deletion depths, with a separate one-step check by weighting each
   parent by the number of ways it grows. */
#include <stdint.h>
#include <string.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint32_t B;
typedef uint64_t U;
enum {MAXN=19};

static inline unsigned depth(int n,const uint8_t *a,const uint8_t *b,U scores){
    uint8_t p[MAXN],q[MAXN];
    memcpy(p,a,MAXN);
    memcpy(q,b,MAXN);
    for(int k=n-1;k>=0;k--){
        int j=p[k];
        if(j==k){
            scores^=(U)1<<(n+k);
        }else{
            int i=q[k];
            U add=(U)1<<(n+2*j-i);
            if(add&scores)return (unsigned)(n-1-k);
            scores^=add|((U)1<<(n+2*j-k))|((U)1<<(n+2*k-i));
            p[i]=(uint8_t)j;
            q[j]=(uint8_t)i;
        }
    }
    return (unsigned)n;
}

static void walk(int n,int r,B freecols,B now,B next,U scores,uint8_t *p,uint8_t *q,
                 U *out,int prefix,int cut){
    if(r==n){
        unsigned d=depth(n,p,q,scores);
        unsigned t=1u-((scores>>(2*n))&1u);
        for(int i=0;i<n;i++){
            U test=((U)1<<(3*n-i))|((U)1<<(2*p[i]));
            t+=!(scores&test);
        }
        out[d]++;
        out[n+1+d]+=t;
        return;
    }
    B opts=freecols&~now;
    if(r<cut){opts&=1u<<(prefix%n);prefix/=n;}
    for(B a=opts;a;a&=a-1){
        B v=a&-a;
        int j=__builtin_ctz(v);
        p[r]=(uint8_t)j;q[j]=(uint8_t)r;
        walk(n,r+1,freecols^v,next,(now|v)<<1,scores|((U)1<<(n+2*j-r)),
             p,q,out,prefix,cut);
    }
}

API int reductions(int n,int prefix,int cut,U *out){
    if(n<1||n>MAXN||cut<0||cut>=n||cut>4)return 1;
    uint8_t p[MAXN]={0},q[MAXN]={0};
    walk(n,0,(1u<<n)-1,0,0,0,p,q,out,prefix,cut);
    return 0;
}
