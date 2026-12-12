/* Exact aggregation by cardinality, with explicit carries in Q products.
 * All buffers are little endian. The caller resets the bins for each pair
 * of middle masks. At most 4*512^2 terms of weight <=38 per pair. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

typedef uint64_t W;
typedef __uint128_t Z;

static inline Z power(unsigned t,int j){
    Z x=1;
    while(j-->0)x*=t;
    return x;
}
static inline Z read_pair(const W *p){
    return (Z)p[0]+((Z)p[1]<<64);
}
static inline void add_product(Z *bins,Z x,Z y,unsigned u){
    W a=(W)x,b=(W)(x>>64),c=(W)y,d=(W)(y>>64);
    Z lo=(Z)a*c;
    Z mid=(Z)a*d+(Z)b*c+(lo>>64);
    Z hi=(Z)b*d+(mid>>64);
    bins[0]+=(Z)(W)lo*u;
    bins[1]+=(Z)(W)mid*u;
    bins[2]+=hi*u;
}
static inline unsigned reflect(unsigned x,int d){
    unsigned out=0;
    for(int i=0;i<d;i++)out=2*out+((x>>i)&1);
    return out;
}
/* kind 0 = both outer endpoints, 1 = left only, 2 = right only.
 * Missing l=K-1 inputs occur precisely for kind 0. */
API int aggregate(int k,unsigned m,int kind,int scale,const W *pk,const W *pl,Z *bins){
    if(k<3 || k>19 || !(k&1) || m>=(1u<<(k-1)) ||
       kind<0 || kind>2 || (scale!=1 && scale!=2) ||
       (kind && (scale!=1 || !pl)))return -1;
    int a=(k+1)/2,n=2*k,r=1<<(a-1);
    Z cap[39];
    W high[512];
    for(int t=1;t<=n;t++)cap[t]=power(t,k-1);
    for(int j=0;j<r;j++)
        high[j]=((W)reflect(2*j+(kind!=1),a)<<(a+k-1))|((W)m<<a);
    for(int i=0;i<r;i++)for(int j=0;j<r;j++){
        unsigned off=2*(i*r+j);
        W T=high[j]|(2*i+(kind!=2));
        int t=__builtin_popcountll(T);
        int width=64-__builtin_clzll(T)-__builtin_ctzll(T);
        if((width==n)!=(kind==0))return -2;
        Z x=read_pair(pk+off);
        if(x<(unsigned)t || x>cap[t]*t)return -3;
        Z y=kind?read_pair(pl+off):0;
        if(kind && (y<(unsigned)t || y>cap[t] || x>y*t))return -4;
        /* All n-width+1 translations, including the one beginning at 0. */
        Z *row=bins+6*t;
        int wt=n-width+1;
        row[0]+=scale*wt;
        row[1]+=x*(scale*wt);
        add_product(row+3,x,x,scale*wt);
        if(wt>1){
            row+=6*(n+1);
            row[0]+=wt-1;
            row[1]+=x*(wt-1);
            row[2]+=y*(wt-1);
            add_product(row+3,x,y,wt-1);
            if(wt>2){
                row+=6*(n+1);
                row[0]+=wt-2;
                row[1]+=x*(wt-2);
                row[2]+=y*(wt-2);
                add_product(row+3,y,y,wt-2);
            }
        }
    }
    return 0;
}

/* Produce a compact stream for entrywise comparison with coefficient.py.
 * The high bits range in [0,2^(a-2)) for widths at most 2K-2.
 * Within fixed middle and high bits, list the bottom bits in increasing
 * order. The second orientation exchanges the two matrix indices.
 */
static inline W reverse64(W x){
    x=__builtin_bswap64(x);
    x=((x>>4)&0x0f0f0f0f0f0f0f0fULL)|((x&0x0f0f0f0f0f0f0f0fULL)<<4);
    x=((x>>2)&0x3333333333333333ULL)|((x&0x3333333333333333ULL)<<2);
    return ((x>>1)&0x5555555555555555ULL)|((x&0x5555555555555555ULL)<<1);
}

API int select_values(int k,unsigned m,int transposed,const W *pairs,
                      uint16_t *lengths,W *out){
    if(k<3 || k>19 || !(k&1) || m>=(1u<<(k-1)))return -1;
    int a=(k+1)/2, r=1<<(a-1), p=0;
    for(int high=0;high<r/2;high++){
        int start=p;
        W base=(((W)high<<(k-1))|m)<<a;
        int j=reflect(high,a)>>1;
        for(int i=0;i<r;i++){
            W v=base|(2*i+1);
            if(__builtin_popcountll(v)>k-1)continue;
            W reflected=reverse64(v)>>__builtin_clzll(v);
            if(v<=reflected){
                int pos=transposed?j*r+i:i*r+j;
                out[p++]=pairs[2*pos];
            }
        }
        lengths[high]=(uint16_t)(p-start);
    }
    return p;
}

/* Compare a whole contiguous coefficient block in its own mask order.
 * The first unequal position is returned. Exact equality includes length. */
API W compare_values(const W *old,W n,const W *newdata,const W *offset,
                     const uint16_t *length,unsigned stride,unsigned rows){
    W pos=0;
    for(unsigned t=0;t<rows;t++){
        W q=offset[t*stride];
        unsigned width=length[t*stride];
        for(unsigned j=0;j<width;j++){
            if(pos>=n)return n+1;
            if(newdata[q+j]!=old[pos])return pos;
            pos++;
        }
    }
    return pos;
}
