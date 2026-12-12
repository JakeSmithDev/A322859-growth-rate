// Appended to the PACKED_PROFILE variant of meet.cu.
// pos[a,i] is the expanded row of mask normalized[i] << a.
// An a-bit shift in the distance mask shifts every occupied label by a.
extern "C" __global__ void expand(const U *data,const U *index,U nindex,
      U h,U nsets,U rowstride,U offset,W digitstride,U ndig,Byte *out,U *overflow,
      const U *pos,U first,U nbase,U shifts) {
    U col=threadIdx.x+blockIdx.x*blockDim.x;
    U i=blockIdx.y;
    if(col>=nindex || i>=nsets) return;
    U v=index[col], p=v&((1u<<h)-1);
    U bits=h;
#ifdef PACKED_PROFILE
    if(h) --bits;
#endif
    const U *row=data+(((W)(v>>h)*nsets+i)<<bits);
    int sign=(__popc(p)&1)?-1:1;
    for(U a=0;a<shifts;++a) {
        U j=pos[a*nbase+first+i];
        if(j==~0u) break;
#ifdef PACKED_PROFILE
        // Zeta over bits >= 1 has already been performed. The two
        // unsigned half-words are the separate cases for the lowest bit.
        U pair=row[p>>1];
        U val=(pair>>16)+((p&1)?0:(pair&65535u));
#else
        U val=row[p];
#endif
        Byte *q=out+(W)j*rowstride+offset+col;
        for(U b=0;b<ndig;++b){
            U carry=(val+127)/255u;
            q[(W)b*digitstride]=sign*((int)val-255*(int)carry);
            val=carry;
        }
        if(val) atomicExch(overflow,1u);
        // If the current required mask contains bit 0, every greater
        // shift is impossible. Such output entries stay zero.
        if(p&1) break;
        p>>=1;
    }
}
