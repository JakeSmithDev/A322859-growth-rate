/* Bottom two products and bottom two separate factors.
   The mask containing bit zero represents both orientations for even n. */
#include "extrema.c"
typedef struct {Extreme first,second;} Pair;
static inline void enter(Pair *a,Wide x,U m){
    if(x>a->second.val)return;
    if(x<a->first.val){a->second=a->first;set_value(&a->first,x,m);}
    else if(x==a->first.val)bump(&a->first,m);
    else if(x<a->second.val)set_value(&a->second,x,m);
    else bump(&a->second,m);
}

API int minima(const Side *a,const Side *b,unsigned n,unsigned L,
               unsigned first,unsigned last,const uint32_t *low,
               const uint32_t *starts,U *res) {
    U all=(1ull<<n)-1;
    for(unsigned h=first;h<last;h++){
        int need=(int)a->k-__builtin_popcount(h);
        if(need<0 || need>(int)L)continue;
        unsigned base=starts[need],end=starts[need+1];
        if(end<=base)continue;
        Pair out[3];
        for(int j=0;j<3;j++)out[j]=(Pair){{~(Wide)0,0,0},{~(Wide)0,0,0}};
        Wide total=0;
        for(unsigned i=base;i<end;i++){
            U m=((U)h<<L)|low[i];
            U x=lookup(a,m),y=lookup(b,all^m);
            if(!x || !y)return 1;
            Wide v=(Wide)x*y;
            total+=v;
            enter(out,v,m);
            enter(out+1,x,m);
            enter(out+2,y,all^m);
        }
        U *r=res+27*(U)h;
        for(int j=0;j<3;j++) {
            store_extreme(r+8*j,&out[j].first);
            store_extreme(r+8*j+4,&out[j].second);
        }
        r[24]=(U)total;r[25]=(U)(total>>64);r[26]=end-base;
    }
    return 0;
}
