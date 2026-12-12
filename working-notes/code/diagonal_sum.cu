// Difference counts for unordered pairs of translation/reflection orbits.
// The representative index i of the first mask never exceeds j of the second.
// SIZE, LOW, SHORT and RESIDUES are supplied by diagonal_sum.py.
using U=unsigned;
using W=unsigned long long;
constexpr U M=65535;
__device__ __forceinline__ U reflect(U m){
    return __brev(m)>>__clz(m);
}
__device__ __forceinline__ void add(W *out,W x){
    #pragma unroll
    for(int i=16;i;i>>=1)x+=__shfl_down_sync(0xffffffffu,x,i);
    if((threadIdx.x&31)==0)atomicAdd(out,x);
}
extern "C" __global__ void diagonal_sum(const U *reps,U start,W *out){
    U i=blockDim.x*blockIdx.x+threadIdx.x,j=start+blockIdx.y/2;
    U a=(i<=j)?reps[i]:1;
    U q=reps[j],b=(blockIdx.y&1)?reflect(q):q;
    U mult=(i<=j && (!(blockIdx.y&1) || q!=b))?
                (1+(i!=j))*(1+(a!=reflect(a))):0;
    int wa=32-__clz(a),wb=32-__clz(b);
    bool neg=(__popc(a)+__popc(b))&1;
    W e[SIZE+1]={1};
    U r[SIZE+1]={1};
    #pragma unroll
    for(int i=0;i<2*SIZE-1;++i){
        int d=(i&1)?(SIZE-1-i/2):(i/2-(SIZE-1));
        U c=__popc((d<0?(a<<(-d)):(a>>d)) & b);
        #pragma unroll
        for(int l=SIZE;l>=1;--l){
            if(l<=i+1 && l>=LOW+i+2-2*SIZE){
                if(SHORT(i,l))e[l]=(U)e[l]+c*(U)e[l-1];
                else e[l]+=c*e[l-1];
                if(RESIDUES){
                    U value=r[l]+c*r[l-1];
                    r[l]=(value&M)+(value>>16);
                }
            }
        }
    }
    #pragma unroll
    for(int l=LOW;l<=SIZE;++l){
        U fac=mult*max(0,l+1-wa)*max(0,l+1-wb);
        add(out+2*(l-LOW),(neg?-e[l]:e[l])*fac);
        if(RESIDUES)
            add(out+2*(l-LOW)+1,(W)(neg?2*M-r[l]:r[l])*fac);
    }
}
