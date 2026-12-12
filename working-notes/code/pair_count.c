/* Exact obstruction at the next slot, with a second sign-sum count. */
#include "combine_fast.c"
typedef __int128 Signed;
typedef struct {
    const Side *g;
    U all;
    U count;
    Wide sum;
    int bad;
    unsigned mode;
} Counts;

static inline void found(Counts *c,U targets){
    c->count++;
    if(c->g){
        U x=lookup(c->g,targets),y=lookup(c->g,c->all^targets);
        if(!x||!y)c->bad=1;
        c->sum+=(Wide)x+y;
    }
}

static void pairs(Counts *c,unsigned d,U free,U targets){
    U poss=free&(free>>d);
    if(!poss)return;
    if(d==1){
        found(c,targets|(poss<<1));
        return;
    }
    if(c->mode && d<=12){
        U low=free&-free;
        U high=((U)1)<<(63-__builtin_clzll(free));
        if(!((free^low)&((low<<(d+1))-1)))return;
        if(!((free^high)&-(high>>d)))return;
    }
    if(c->mode>1 && d<=9){
        U v=free;
        unsigned l=1;
        while(l*2<=d){v|=v<<l;l*=2;}
        if(l<d)v|=v<<(d-l);
        U hit=free&(v<<1);
        /* Left-neighbor coverage alone is not necessary. An isolated
           position has neither a left nor a right neighbor within d. */
        v=free;l=1;
        while(l*2<=d){v|=v>>l;l*=2;}
        if(l<d)v|=v>>(d-l);
        if(free&~(hit|(v>>1)))return;
    }
    for(;poss;poss&=poss-1){
        U bit=poss&-poss,v=bit<<d;
        pairs(c,d-1,free^bit^v,targets|v);
    }
}

API int obstruct(const Side *g,unsigned k,unsigned d,U free,U targets,unsigned mode,U *out){
    if(k<4||k>17||d<1||d>k||(unsigned)__builtin_popcountll(free)!=2*d)return 1;
    Counts c={g,((U)1<<(2*k))-1,0,0,0,mode};
    pairs(&c,d,free,targets);
    out[0]=2*c.count;out[1]=(U)c.sum;out[2]=(U)(c.sum>>64);
    return c.bad;
}

API int signsum(int k,U start,U end,U *out){
    if(k<1||k>21||start>end||end>((U)1<<(2*k-1)))return 1;
    Signed s=0;
    for(U m=start;m<end;m++){
        int sign=1-2*(__builtin_popcountll(m)&1);
        int64_t z=sign;
        int d=1;
        for(;d<=k && d<=12;d++){
            int q=2*k-d-2*__builtin_popcountll((m^(m>>d))&(((U)1<<(2*k-d))-1));
            z*=q;
            if(!z)break;
        }
        if(!z)continue;
        Signed w=z;
        for(;d<=k;d++){
            int q=2*k-d-2*__builtin_popcountll((m^(m>>d))&(((U)1<<(2*k-d))-1));
            w*=q;
        }
        s+=w;
    }
    out[0]=(U)s;out[1]=(U)(((Wide)s)>>64);
    return 0;
}
