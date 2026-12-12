/* Deterministic pair contractions for the coefficient of 1/n.
   C11. The arguments are row-major arrays of doubles. No permutation data.
 */
#include <stdint.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
API void pair_terms_slope(int n,int begin,int end,int alpha,int beta,const double *p,
                    const double *M,const double *U,const double *G,
                    const double *Q,const double *S,double *out) {
    const int h=2*n,l=(alpha+beta)*n;
    for(int a=begin;a<end;a++){
        double total1=0,total2=0,total3=0;
        for(int b=n;b<h;b++){
            const int s=alpha*(b-n)+beta*(n-a);
            const double pe=p[a*n+b-n];
            double row1=0,row2=0,row3=0;
            for(int c=0;c<n;c++){
                const double gt=G[a*h+c]+G[b*h+c];
                const double qt=Q[a*h+c]+Q[b*h+c];
                const double ut=U[c*l+s];
                double u2=0,b2=0,t2=0;
                for(int d=n;d<h;d++){
                    const int r=alpha*(d-n)+beta*(n-c);
                    const double pf=p[c*n+d-n];
                    const double x=M[s*l+r];
                    const double y=gt+G[a*h+d]+G[b*h+d];
                    const double u=U[a*l+r]+U[b*l+r];
                    const double v=ut+U[d*l+s];
                    const double q=qt+Q[a*h+d]+Q[b*h+d];
                    const double sy=x+u+v;
                    const double product=u*v;
                    const double t=(b==d?S[a*h+c]:0)+(a==c?S[b*h+d]:0)
                                  +S[a*h+c]*S[b*h+d]+S[a*h+d]*S[b*h+c];
                    u2+=pf*y*(product+y*(sy*.5+y/6));
                    b2+=pf*q*(product+y*(sy+y*.5));
                    t2+=pf*t*(sy+y);
                }
                row1+=u2;
                row2+=b2;
                row3+=t2;
            }
            total1+=pe*row1;
            total2+=pe*row2;
            total3+=pe*row3;
        }
        out[3*a]=total1;
        out[3*a+1]=total2;
        out[3*a+2]=total3*.5;
    }
}
API void pair_terms(int n,int begin,int end,const double *p,
                    const double *M,const double *U,const double *G,
                    const double *Q,const double *S,double *out) {
    pair_terms_slope(n,begin,end,2,1,p,M,U,G,Q,S,out);
}
