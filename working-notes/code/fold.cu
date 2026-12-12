// Normalized slot sets. Targets may repeat, so gather by integer addition.
// Each target sums at most k-t+1 right profiles of order (k-t)!.
extern "C" __global__ void fold_right(const U *data, const U *index,
        const U *target, U count, U h, U rows, U stride, U *out){
    U y=blockIdx.y;
    U j=blockIdx.x*blockDim.x+threadIdx.x;
    if(j>=count) return;
    U x=index[j];
    U v=data[(((W)(x>>h)*rows+y)<<h)+(x&((1u<<h)-1))];
    if(v) atomicAdd(out+(W)y*stride+target[j],v);
}

extern "C" __global__ void fold_digits(const U *src, U stride, U rows,
        U ndig, Byte *out, U *error, U *flags){
    U col=blockIdx.x*blockDim.x+threadIdx.x;
    if(col>=stride) return;
    U flag=0;
    for(U y=blockIdx.y;y<rows;y+=gridDim.y){
        U val=src[(W)y*stride+col];
        for(U j=0;j<ndig;++j){
            U next=(val+127)/255u;
            int part=(int)val-255*(int)next;
            out[((W)j*rows+y)*stride+col]=part;
            if(part) flag|=1u<<j;
            val=next;
        }
        if(val) atomicExch(error,1u);
    }
    flags[blockIdx.y*stride+col]=flag;
}
