// Exact elementary symmetric coefficients modulo 2^64 for slot counts
// LOW through K. sets contains nonempty allowed masks of at most K values.
using U=unsigned;
using W=unsigned long long;

extern "C" __global__ void coefficient(const W *sets, W *out, U n){
    constexpr U END=1u<<(K-1);
    U thread=blockDim.x*blockIdx.x+threadIdx.x;
    U y=thread/END;
    U u=2*(thread%END)+1;
    W x=y<n?sets[y]:0;
    W e[K+1];
    e[0]=1;
    #pragma unroll
    for(int j=1;j<=K;++j)e[j]=0;
    // Use the short diagonals at the two ends first.
    #pragma unroll
    for(int i=0;i<WID+K-1;++i){
        int d=i<2*K-2?((i&1)?(WID-1-i/2):(i/2-(K-1))):i-(2*K-2);
        U v=d<0?((U)x<<(-d)):(U)(x>>d);
        U c=__popc(v&u);
        #pragma unroll
        for(int j=K;j>=1;--j){
            if(j<=i+1 && j>=i-WID+2+LOW-K){
                if(SMALL(i,j))e[j]=(U)e[j]+(U)e[j-1]*c;
                else e[j]+=e[j-1]*c;
            }
        }
    }
    int w=32-__clz(u);
    #pragma unroll
    for(int j=LOW;j<=K;++j){
        W wt=max(0,j+1-w);
        if((j-__popc(u))&1)wt=-wt;
        W val=e[j]*wt;
        #pragma unroll
        for(int step=16;step;step>>=1)
            if(END>(U)step)val+=__shfl_down_sync(0xffffffffu,val,step);
        if(y<n && (thread&(min(32u,END)-1))==0)atomicAdd(out+(W)(j-LOW)*n+y,val);
    }
}
