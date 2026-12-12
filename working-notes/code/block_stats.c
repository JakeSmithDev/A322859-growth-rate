/* Subset sums related to (260)-(273). Same lookup, different statistics.
   Build as an individual shared library, not linked to combine_fast. */
#include <math.h>
#include "combine_fast.c"

enum { ISIZE=14, DSIZE=21 };
static inline void digits(U *r,Wide a) {
    r[0]=(U)a;
    r[1]=(U)(a>>64);
}
API int subset_stats(const Side *a,unsigned n,unsigned L,unsigned first,unsigned end,
                     const uint32_t *low,const uint32_t *starts,const double *B,
                     const double *left_u,const double *left_w,
                     double mean,double norm,U *io,double *out) {
    const U all=(1ull<<n)-1;
    const int k=(int)a->k;
    for(unsigned h=first;h<end;h++){
        int need=k-__builtin_popcount(h);
        if(need<=0 || need>(int)L)continue;
        Wide prod=0,total=0,squares=0,top=0,bot=~(Wide)0;
        U best=0,worst=0;
        const U base=(U)h<<L;
        int run=2*need-(int)L;
        double uh=0,wh=0;
        for(unsigned j=L;j<n;j++){
            int step=(base>>j&1) ? 1 : -1;
            run+=step;
            uh+=0.5*step*B[j];
            wh+=run*run;
        }
        if(run!=0)return 2;
        double z[DSIZE]={0};
        for(unsigned i=starts[need];i<starts[need+1];i++){
            U m=base|low[i];
            U x=lookup(a,m),y=lookup(a,all^m);
            if(!x || !y)return 1;
            Wide xy=(Wide)x*y;
            prod+=xy;
            total+=x+y;
            squares+=(Wide)x*x+(Wide)y*y;
            if(xy>top || (xy==top && m<best)){best=m;top=xy;}
            if(xy<bot || (xy==bot && m<worst)){worst=m;bot=xy;}
            double X=log((double)x)-norm;
            double Y=log((double)y)-norm;
            double W=(left_w[i]+wh)/(k*k);
            double U0=left_u[i]+uh;
            double rel=(double)xy/mean;
            double d=(X+Y)/2,e=(X-Y)/2;
            z[0]+=1;
            z[1]+=d;
            z[2]+=d*d+e*e;
            z[3]+=d*(d*d+3*e*e);
            z[4]+=d*d*d*d+6*d*d*e*e+e*e*e*e;
            z[5]+=U0*U0;
            z[6]+=U0*e;
            z[7]+=d*d+(e+U0)*(e+U0);
            z[8]+=X*Y;
            z[9]+=W;
            z[10]+=W*W;
            z[11]+=rel;
            z[12]+=rel*W;
            z[13]+=rel*U0*U0;
            z[14]+=rel*rel;
            z[15]+=fabs(rel-1)*0.5;
            z[16]+=rel*log(rel);
            z[17]+=rel*d;
            z[18]+=rel*(d*d+e*e);
            z[19]+=rel*U0*e;
            z[20]+=e*e;
        }
        U *r=io+(U)h*ISIZE;
        digits(r,prod);digits(r+2,total);digits(r+4,squares);
        digits(r+6,top);digits(r+8,bot);
        r[10]=best;r[11]=worst;
        r[12]=starts[need+1]-starts[need];r[13]=h;
        for(int p=0;p<DSIZE;p++)out[(U)h*DSIZE+p]=z[p];
    }
    return 0;
}
