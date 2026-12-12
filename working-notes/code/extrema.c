/* Top two distinct values of F(S)F(Sc) and the minimum, with multiplicities.
   For even sizes visit one orientation with bit zero set. */
#include "combine_fast.c"
typedef struct {Wide val;U count,mask;} Extreme;
static inline void set_value(Extreme *q,Wide val,U m){
    q->val=val;q->count=1;q->mask=m;
}
static inline void bump(Extreme *q,U m) {
    q->count++;
    if(m<q->mask)q->mask=m;
}
static inline void store_extreme(U *out,const Extreme *a) {
    out[0]=(U)a->val;out[1]=(U)(a->val>>64);
    out[2]=a->count;out[3]=a->mask;
}

API int extrema(const Side *a,const Side *b,unsigned n,unsigned L,
                unsigned first,unsigned last,const uint32_t *low,
                const uint32_t *starts,U *res) {
    U all=(1ull<<n)-1;
    const U even=all&0x5555555555555555ull,odd=all^even;
    for(unsigned h=first;h<last;h++){
        int need=(int)a->k-__builtin_popcount(h);
        if(need<0 || need>(int)L)continue;
        Extreme top={0,0,0},second={0,0,0},bottom={~(Wide)0,0,0};
        Wide total=0;
        U npe=0;
        unsigned base=starts[need],end=starts[need+1];
        if(end<=base)continue;
        for(unsigned i=base;i<end;i++){
            U m=((U)h<<L)|low[i];
            U x=lookup(a,m),y=lookup(b,all^m);
            if(!x || !y)return 1;
            Wide v=(Wide)x*y;
            total+=v;
            if(v>top.val){second=top;set_value(&top,v,m);}
            else if(v==top.val)bump(&top,m);
            else if(v>second.val)set_value(&second,v,m);
            else if(v==second.val)bump(&second,m);
            if(v<bottom.val)set_value(&bottom,v,m);
            else if(v==bottom.val)bump(&bottom,m);
            if((m==even || m==odd) && v>0)npe++;
        }
        U *out=res+16*(U)h;
        store_extreme(out,&top);store_extreme(out+4,&second);store_extreme(out+8,&bottom);
        out[12]=(U)total;out[13]=(U)(total>>64);
        out[14]=end-base;out[15]=npe;
    }
    return 0;
}
