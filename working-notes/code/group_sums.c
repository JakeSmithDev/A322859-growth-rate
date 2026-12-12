/* Exact sums by width of a nonempty set, translated to start at zero. */
#include "combine_fast.c"

API int sums_by_width(const Side *g,unsigned begin,unsigned end,
                      const uint32_t *low,const uint32_t *starts,U *io){
    for(unsigned h=begin;h<end;h++){
        int need=(int)g->k-__builtin_popcount(h);
        Wide first=0,second=0;
        U n=0;
        if(need>0 && need<=(int)g->k){
            for(unsigned p=starts[need];p<starts[need+1];p++){
                U m=((U)h<<g->k)|low[p],x=lookup(g,m);
                if(!x)return 1;
                n+=1;
                first+=x;
                second+=(Wide)x*x;
            }
        }
        U *z=io+5*h;
        z[0]=n;
        z[1]=(U)first;
        z[2]=(U)(first>>64);
        z[3]=(U)second;
        z[4]=(U)(second>>64);
    }
    return 0;
}
