/* Outer products of profiles of the complementary parity classes.
   The worst sum is at most binom(30,15)*(15!)^2 = 30!, below 2^108. */
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
typedef uint32_t Index;
typedef unsigned __int128 Wide;

API int defects_pair(const U *a,const U *b,const Index *ia,const Index *ib,
                     unsigned n,unsigned p,unsigned q,U *out) {
    if(!p || p>176 || !q || q>176 || n>155117520)return 1;
    Wide *mat=calloc(p*q,sizeof(Wide));
    if(!mat)return 2;
    for(unsigned i=0;i<n;i++){
        const U *x=a+(size_t)ia[i]*p;
        const U *y=b+(size_t)ib[i]*q;
        for(unsigned j=0;j<p;j++){
            if(!x[j]) continue;
            Wide *row=mat+(size_t)j*q;
            for(unsigned l=0;l<q;l++)
                row[l]+=(Wide)x[j]*y[l];
        }
    }
    for(unsigned i=0;i<p*q;i++){
        out[2*i]=(U)mat[i];out[2*i+1]=(U)(mat[i]>>64);
    }
    free(mat);
    return 0;
}
