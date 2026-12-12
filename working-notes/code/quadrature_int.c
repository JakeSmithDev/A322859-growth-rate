/* Integer cubature for the first coefficient. 64-bit entries with
   56 fractional bits, signed 128-bit intermediate products and sums.
   Each output row holds eight signed 128-bit partial sums. */
#include <stdint.h>
#include <stddef.h>
#if defined(_WIN32)
#define API __declspec(dllexport)
#else
#define API
#endif
typedef int64_t small;
typedef __int128 wide;
#define BITS 56
#define ONE (INT64_C(1)<<BITS)
#define HALF (ONE>>1)
static inline wide rounded(wide x) {return (x+HALF)>>BITS;}
static inline wide product(wide x,wide y) {return rounded(x*y);}
static inline small times(small x,small y) {return (small)rounded((wide)x*y);}
static inline int score(int n,int i,int j) {
    int m=n/2;
    return (i>=m?4*m-i+m:m-i)+j;
}
API int fractional_bits(void) {return BITS;}
API void tau_integrands(int n,const small *g,const small *S,const small *G,
                        const small *U,wide *out){
    const int h=2*n,l=3*n;
    for(int i=0;i<h+l;i++)out[i]=0;
    for(int a=0;a<n;a++)for(int j=0;j<n;j++){
        const int b=j+n,s=score(n,a,j);
        const small y=G[h*a+a]+G[h*b+b]+2*G[h*a+b];
        const small u=U[l*a+s]+U[l*b+s];
        const small p=g[n*a+j];
        const small twice_h=2*(p+S[h*a+b]+u)+y;
        const small term=times(p,twice_h);
        out[a]+=term;out[b]+=term;out[h+s]+=term;
    }
    for(int i=0;i<h+l;i++){
        wide x=out[i]+n/2;
        out[i]=x/n-(x<0&&x%n!=0);
    }
}
API void tau_terms(int n,const small *S,const small *G,const small *J,
                   const small *U,const small *tau,wide *out){
    const int h=2*n,l=3*n;
    wide total=0;
    for(int a=0;a<h+l;a++)total+=n*product(tau[a],tau[a]);
    for(int a=0;a<h;a++){
        for(int b=0;b<h;b++)
            total+=product(product(tau[a],tau[b]),S[h*a+b]+G[h*a+b]-ONE/4);
        for(int s=0;s<l;s++)
            total+=2*product(product(tau[a],tau[h+s]),U[l*a+s]);
    }
    for(int s=0;s<l;s++)for(int t=0;t<l;t++)
        total+=product(product(tau[h+s],tau[h+t]),J[l*s+t]);
    *out=-3*total;
}
API void local_terms(int n,int first,int last,const small *g,const small *S,
                     const small *G,const small *J,const small *U,wide *out){
    const int h=2*n,l=3*n;
    for(int a=first;a<last;a++){
        wide p1=0,p2=0,p3=0,p4=0;
        for(int i=a;i<h;i+=n){
            p1-=6*product(S[h*i+i],S[h*i+i]);
            for(int j=0;j<h;j++){
                const small v=S[h*i+j];
                const small q=times(v,v);
                p2+=6*q-8*product(q,v);
            }
        }
        for(int i=a;i<l;i+=n){
            p1-=6*product(J[l*i+i],J[l*i+i]);
            for(int j=0;j<l;j++){
                const small v=J[l*i+j];
                p2-=8*product(times(v,v),v);
            }
        }
        for(int j=0;j<n;j++){
            const int b=j+n,s=score(n,a,j);
            const small y=G[h*a+a]+G[h*b+b]+2*G[h*a+b];
            const small u=U[l*a+s]+U[l*b+s];
            const small p=g[n*a+j];
            const small r=S[h*a+b];
            wide firstpart=product(p,(wide)12*(S[h*a+a]+S[h*b+b]-ONE)+(wide)32*p+(wide)48*r);
            wide second=24*product(u,u)+12*product(r+p,2*u+y)+12*product(u,y)+3*product(y,y);
            p3+=product(p,firstpart+second);
            for(int t=0;t<l;t++){
                const small x=U[l*a+t]+U[l*b+t];
                p4+=8*product(p,product(times(x,x),3*J[l*s+t]+x));
            }
        }
        out[8*a]=p1;out[8*a+1]=p2;out[8*a+2]=p3;out[8*a+3]=p4;
    }
}
API void pair_terms_int(int n,int first,int last,const small *restrict g,
                 const small *restrict S,const small *restrict G,
                 const small *restrict J,const small *restrict U,wide *restrict out){
    const int m=n/2,h=2*n,l=3*n;
    for(int a=first;a<last;a++){
        wide reg=0,single=0,both=0;
        for(int c0=0;c0<=a;c0++)for(int parity=0;parity<2;parity++){
            const int c=c0+parity*m;
            const int weight=a==c0?2:4;
            const small ac=S[h*a+c];
            wide sr=0,ss=0,sb=0;
            for(int b=n;b<h;b++){
                const int s=score(n,a,b-n);
                const int r0=score(n,c,0);
                const small pe=g[n*a+b-n];
                const small bc=S[h*b+c];
                const small y0=G[h*a+c]+G[h*b+c];
                const small q0=ac+bc-ONE;
                const small w0=U[l*c+s];
                for(int j=0;j<n;j++){
                    const int d=n+j,r=r0+j;
                    const small bd=S[h*b+d];
                    const small ad=S[h*a+d];
                    const small u=U[l*a+r]+U[l*b+r];
                    const small w=w0+U[l*d+s];
                    const small x=J[l*s+r]+u+w;
                    const small y=y0+G[h*a+d]+G[h*b+d];
                    const small q=q0+ad+bd;
                    const small D=(small)rounded((wide)ac*bd+(wide)ad*bc);
                    const small gg=times(pe,g[n*c+j]);
                    const small yy=times(y,y);
                    const small yx=times(y,x);
                    const small uw=times(u,w);
                    const wide b0=(wide)6*uw+(wide)3*yx+yy;
                    const wide b1=(wide)6*(uw+yx)+(wide)3*yy;
                    const wide p6=rounded(b0*y+b1*q+(wide)6*D*(x+y));
                    sr+=product(gg,p6);
                    if(a==c||b==d||r==s){
                        wide z=0;
                        if(a==c)z+=b1+6*product(bd,x+y);
                        if(b==d)z+=b1+6*product(ac,x+y);
                        if(r==s)z+=(wide)3*yy+6*(product(q,y)+D);
                        ss+=product(gg,z);
                        if(a==c&&b==d)sb+=6*product(gg,2*y+ac+bd);
                    }
                }
            }
            reg+=weight*sr;single+=weight*ss;both+=weight*sb;
        }
        out[8*a+5]=-2*reg;out[8*a+6]=-2*single;out[8*a+7]=-2*both;
    }
}
