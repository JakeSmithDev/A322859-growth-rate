/* Histogram of available columns at offsets -1..k, given k successful
   slots in 2k columns. The last step can be summed by bit intersections. */
#include <stdint.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
enum {MAX_K=12};

static inline U legal(U a,U scores,int k,int i){
    return a&~(scores>>(k-i));
}

static void place(int k,int r,U a,U scores,U *hist,int direct){
    const U choices=legal(a,scores,k,r);
    const int stride=k+2;
    if(!choices)return;
    if(r==k-1&&!direct){
        /* The same column and a newly occupied score remove up to two
           distinct options, except at the last offset itself. */
        int total=__builtin_popcountll(choices);
        for(int i=-1;i<=k;i++){
            U v=legal(a,scores,k,i);
            int b=__builtin_popcountll(v);
            U shifted=i<r ? (v<<(r-i)) : (i>r ? (v>>(i-r)) : 0);
            int first=__builtin_popcountll(choices&(v|shifted));
            int twice=__builtin_popcountll(choices&v&shifted);
            U *p=hist+(i+1)*stride+b;
            p[0]+=(U)(total-first);
            p[-1]+=(U)(first-twice);
            p[-2]+=(U)twice;
        }
        return;
    }
    for(U options=choices;options;options&=options-1){
        U bit=options&-options;
        U rem=a^bit,next=scores|(bit<<(k-r));
        if(r==k-1){
            for(int i=-1;i<=k;i++){
                int b=__builtin_popcountll(legal(rem,next,k,i));
                hist[(i+1)*stride+b]++;
            }
        }else place(k,r+1,rem,next,hist,direct);
    }
}

API int extension(int k,int j0,int j1,U *hist,int direct){
    if(k<1||k>MAX_K||j0>=2*k||j1>=2*k)return 1;
    U a=((U)1<<(2*k))-1,scores=0;
    int r=0;
    if(j0>=0){
        if(k<3||j1<0)return 1;
        U x=(U)1<<j0,y=(U)1<<j1;
        if(j0==j1||j1==j0+1)return 0;
        a^=x|y;
        scores=(x<<k)|(y<<(k-1));
        r=2;
    }
    place(k,r,a,scores,hist,direct);
    return 0;
}
