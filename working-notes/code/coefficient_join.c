/* Subset differences, extraction and independent multiplicative sum.
 * The comparison only invokes lookup() when an old cut table is supplied.
 * The ordering of the new table uses the rank of the mask after translating
 * its minimum to zero and deleting that bit.
 */
#include "combine_fast.c"
#define STEP 12
#define WORD (1u<<STEP)
static U bin[37][37],rank_piece[3][19][WORD];

API void ranks(void) {
    build_ranks(); /* only used for the optional comparison */
    for(int n=0;n<=36;n++){
        bin[n][0]=bin[n][n]=1;
        for(int j=1;j<n;j++)bin[n][j]=bin[n-1][j-1]+bin[n-1][j];
    }
    for(unsigned b=0;b<3;b++)for(unsigned t=0;t<=18;t++){
        for(unsigned x=1;x<WORD;x++){
            unsigned i=31-__builtin_clz(x),j=t+__builtin_popcount(x);
            rank_piece[b][t][x]=rank_piece[b][t][x^(1u<<i)]+bin[b*STEP+i][j];
        }
    }
}
static inline U id(U y){
    unsigned a=y&(WORD-1),b=(y>>STEP)&(WORD-1),c=y>>(2*STEP);
    return rank_piece[0][0][a]+rank_piece[1][__builtin_popcount(a)][b]+
           rank_piece[2][__builtin_popcountll(y&((1u<<(2*STEP))-1))][c];
}
static inline U get_id(U x){
    return id(x>>(1+__builtin_ctzll(x)));
}
static inline U small_Q(const U *h,U x){
    return x?h[x>>(__builtin_ctzll(x)+1)]:0;
}
static inline void put(U *h,U x,U a,int mode,U high){
    if(mode<0)h[x>>1]=a;
    else {
        /* Separate the last width according to the presence of bit 1.
         * The two terms at mode 1 might be processed by different threads. */
        U index=(x^high)>>2;
        if(!mode){
            if(!(x&2))h[index]=a;
        }else __atomic_fetch_add(h+index,x&2?a:0-a,__ATOMIC_RELAXED);
    }
}
/* Reconstruct both orientations. at most hi-lo input coefficients. */
API int expand_q(U *h,U lo,U hi,const U *in,U count,
                 unsigned k,unsigned top,int mode,U high){
    U p=0;
    for(U v=lo;v<hi;v++){
        U x=2*v+1;
        unsigned size=__builtin_popcountll(x);
        if(size>top)continue;
        U y=reverse64(x)>>__builtin_clzll(x);
        if(y<x)continue;
        if(p>=count || (mode>=0 && (x&high)==0))return 1;
        U a=in[p++];
        if(size>k)continue;
        put(h,x,a,mode,high);
        if(y>x)put(h,y,a,mode,high);
    }
    return p!=count;
}
/* Difference at the anchored bit. Decreasing dyadic ranges are disjoint
 * from the (smaller) indices read on the right. */
API void anchor(U *h,U lo,U hi){
    for(U i=lo;i<hi;i++)h[i]-=h[i>>(1+__builtin_ctzll(i))];
}
static inline U base(const U *h,U a,U high){
    return small_Q(h,a)-h[a>>1]-small_Q(h,a|high);
}
API void endpoints(U *z,const U *h,U lo,U hi,U high,int mode){
    for(U i=lo;i<hi;i++){
        U a=i<<2;
        U b=base(h,a,high);
        z[i]+=mode?base(h,a|2,high)-b:b;
    }
}
/* On each disjoint block do the low bits in cache in a single pass. */
API void local_subtract(U *h,U lo,U hi,U block){
    for(U a=lo;a<hi;a+=block){
        for(U m=1;m<block;m*=2){
            for(U b=a;b<a+block;b+=m*2){
                for(U j=b;j<b+m;j++)h[j+m]-=h[j];
            }
        }
    }
}
/* High bits with a separate barrier after each bit. */
API void subtract(U *h,U lo,U hi,U bit){
    U i=lo;
    while(i<hi){
        U a=i+(i&~(bit-1));
        U n=bit-(i&(bit-1));
        if(n>hi-i)n=hi-i;
        for(U j=a;j<a+n;j++)h[j+bit]-=h[j];
        i+=n;
    }
}
API U extract(U *dest,const U *h,U lo,U hi,int k,U bound,
              int mode,U high,U end){
    U total=0;
    int need=mode<0?k-1:k-2-mode;
    for(U i=lo;i<hi;i++){
        if(__builtin_popcountll(i)!=need)continue;
        U v=h[i];
        U y=mode<0?i:(high>>1)|(i<<1)|(U)mode;
        U r=id(y);
        if(!v || v>bound || r>=end)return ~(U)0;
        dest[r]=v;
        total++;
    }
    return total;
}
API U check_cut(const Side *old,const U *vals,U lo,U hi,int k){
    U cnt=0;
    for(U y=lo;y<hi;y++){
        if(__builtin_popcountll(y)!=k-1)continue;
        U v=vals[id(y)];
        if(!v || lookup(old,2*y+1)!=v)return ~(U)0;
        cnt++;
    }
    return cnt;
}
/* Every subset is visited, including both complementary orientations
 * on the even boards. Split the 128-bit nonnegative partial products. */
API int pair_all(const U *larger,const U *smaller,unsigned n,unsigned k,
                 unsigned l,unsigned begin,unsigned end,const uint32_t *low,
                 const uint32_t *start,U *results){
    U full=(1ull<<n)-1;
    for(unsigned i=begin;i<end;i++){
        int need=(int)k-__builtin_popcount(i);
        Wide sum=0;
        U count=0;
        if(need>=0 && (unsigned)need<=l){
            for(unsigned j=start[need];j<start[need+1];j++){
                U a=((U)i<<l)|low[j];
                U x=larger[get_id(a)],y=smaller[get_id(full^a)];
                if(!x || !y)return 1;
                sum+=(Wide)x*y;
                count++;
            }
        }
        results[3*i]=(U)sum;
        results[3*i+1]=(U)(sum>>64);
        results[3*i+2]=count;
    }
    return 0;
}
