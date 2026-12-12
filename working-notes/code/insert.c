/* Enumerate a valid permutation with its forward and reverse insertion data. */
#include <stdint.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint32_t B;
typedef uint64_t U;
enum {LIMIT=19};
typedef struct {
    int n;
    U *tab;
    B p[LIMIT],small,large;
    B *witness;
} Context;

static void grow(Context *a,int r,B freecols,B now,B next,U scores,B blocked_rows,
                 B blocked_cols,B hit,int last,unsigned prefix,int cut){
    int n=a->n;
    B opts=freecols&~now;
    if(r==n-1){
        if(!opts)return;
        int j=__builtin_ctz(opts);
        B both=hit|(((blocked_rows>>r)&1u)*opts);
        B t=(B)(n+1)-((B)(scores>>(2*n))&1u)-__builtin_popcount(both|blocked_cols);
        int reverse=(j==n-1)||!(scores&((U)1<<(n+2*j-last)));
        a->tab[reverse*(n+2)+t]++;
        if(t<a->small || t>a->large){
            a->p[r]=(B)j;
            if(t<a->small){
                a->small=t;
                for(int i=0;i<n;i++)a->witness[i]=a->p[i];
            }
            if(t>a->large){
                a->large=t;
                for(int i=0;i<n;i++)a->witness[n+i]=a->p[i];
            }
        }
        return;
    }
    if(r<cut){opts&=1u<<(prefix%n);prefix/=n;}
    for(B open=opts;open;open&=open-1){
        B bit=open&-open;
        int j=__builtin_ctz(bit);
        int s=n+2*j-r;
        B rows=blocked_rows;
        B cols=blocked_cols;
        if(s>2*n)rows|=1u<<(3*n-s);
        else if(s<2*n && !(s&1))cols|=1u<<(s/2);
        a->p[r]=(B)j;
        grow(a,r+1,freecols^bit,next,(now|bit)<<1,scores|((U)1<<s),rows,cols,
             hit|(((blocked_rows>>r)&1u)*bit),j==n-1?r:last,prefix,cut);
    }
}

API int insertions(int n,unsigned prefix,int cut,U *table,B *wit){
    if(n<1||n>LIMIT||cut<0||cut>=n||cut>4)return 1;
    Context state={n,table,{0},(B)n+2,0,wit};
    grow(&state,0,(1u<<n)-1,0,0,0,0,0,0,0,prefix,cut);
    return 0;
}
