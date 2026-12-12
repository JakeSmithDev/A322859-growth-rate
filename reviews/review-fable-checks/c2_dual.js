// Check 2 (referee): independent double-precision minimisation of the reduced dual (20)
//   D(a,b) = -1 - int a - int b + int_{-1}^{2} log(1 + T(e^{a+b}))(s) ds
// NO symmetry assumption: a = Legendre series on [0,1] (degree d, constant removed as gauge),
// b = separate Legendre series on [0,1/2] and on [1/2,1]. Newton's method from zero.
// Then: marginal residuals of G = A B H with H = 1/(1+T(AB)), ranges of G and TG, and the
// two-sided bound (21) (with the score residual exactly zero by construction).
function gauss(n){ // Gauss-Legendre nodes/weights on [-1,1]
  const x=new Float64Array(n), w=new Float64Array(n);
  for(let i=0;i<n;i++){ let z=Math.cos(Math.PI*(i+0.75)/(n+0.5)), pp=0;
    for(let it=0;it<100;it++){ let p1=1,p2=0; for(let j=1;j<=n;j++){ const p3=p2; p2=p1; p1=((2*j-1)*z*p2-(j-1)*p3)/j; }
      pp=n*(z*p1-p2)/(z*z-1); const dz=p1/pp; z-=dz; if(Math.abs(dz)<1e-16) break; }
    x[i]=z; w[i]=2/((1-z*z)*pp*pp); }
  return {x,w}; }
function leg(d,t,out,off){ out[off]=1; if(d>=1) out[off+1]=t; for(let k=2;k<=d;k++) out[off+k]=((2*k-1)*t*out[off+k-1]-(k-1)*out[off+k-2])/k; }
function solveLin(A,b,n){ // Gaussian elimination with partial pivoting; A is n*n row-major (destroyed)
  for(let c=0;c<n;c++){ let piv=c; for(let r=c+1;r<n;r++) if(Math.abs(A[r*n+c])>Math.abs(A[piv*n+c])) piv=r;
    if(piv!==c){ for(let k=0;k<n;k++){ const t=A[c*n+k]; A[c*n+k]=A[piv*n+k]; A[piv*n+k]=t; } const t=b[c]; b[c]=b[piv]; b[piv]=t; }
    for(let r=c+1;r<n;r++){ const f=A[r*n+c]/A[c*n+c]; if(f===0) continue; for(let k=c;k<n;k++) A[r*n+k]-=f*A[c*n+k]; b[r]-=f*b[c]; } }
  for(let c=n-1;c>=0;c--){ let s=b[c]; for(let k=c+1;k<n;k++) s-=A[c*n+k]*b[k]; b[c]=s/A[c*n+c]; }
  return b; }
function setup(d,q){
  const nz=d+2*(d+1); // a_1..a_d | bL_0..bL_d | bR_0..bR_d
  const G=gauss(q); const rows=[]; // list of outer nodes: {W, inner:[{w,X}]}
  const tmp=new Float64Array(d+1);
  function feat(x,y){ const X=new Float64Array(nz); leg(d,2*x-1,tmp,0); for(let k=1;k<=d;k++) X[k-1]=tmp[k];
    if(y<0.5){ leg(d,4*y-1,tmp,0); for(let k=0;k<=d;k++) X[d+k]=tmp[k]; } else { leg(d,4*y-3,tmp,0); for(let k=0;k<=d;k++) X[2*d+1+k]=tmp[k]; }
    return X; }
  for(let panel=-1;panel<=1;panel++) for(let o=0;o<q;o++){
    const s=panel+0.5+0.5*G.x[o], W=0.5*G.w[o]; const inner=[];
    const segs = panel===-1 ? [[-s,1,'L']] : panel===0 ? [[0,1-s,'L'],[1-s,1,'R']] : [[0,2-s,'R']];
    for(const [lo,hi,side] of segs) for(let j=0;j<q;j++){ const x=(lo+hi)/2+G.x[j]*(hi-lo)/2; let y=(s+x)/2;
      // keep y strictly on the intended side of 1/2
      if(side==='L'&&y>=0.5) y=0.5-1e-300; if(side==='R'&&y<0.5) y=0.5;
      const X=new Float64Array(nz); leg(d,2*x-1,tmp,0); for(let k=1;k<=d;k++) X[k-1]=tmp[k];
      if(side==='L'){ leg(d,4*y-1,tmp,0); for(let k=0;k<=d;k++) X[d+k]=tmp[k]; } else { leg(d,4*y-3,tmp,0); for(let k=0;k<=d;k++) X[2*d+1+k]=tmp[k]; }
      inner.push({w:0.5*G.w[j]*(hi-lo)/2, X}); }
    rows.push({s,W,inner}); }
  const lin=new Float64Array(nz); lin[d]=-0.5; lin[2*d+1]=-0.5; // -int b = -(bL_0+bR_0)/2 ; int a = 0
  return {d,q,nz,rows,lin,feat,G};
}
function evalD(S,z,wantHess){
  const {nz,rows,lin}=S; let D=-1; const g=new Float64Array(nz), H=wantHess?new Float64Array(nz*nz):null;
  for(let m=0;m<nz;m++){ D+=lin[m]*z[m]; g[m]=lin[m]; }
  const mu=new Float64Array(nz);
  for(const r of rows){ let c=0; const e=new Float64Array(r.inner.length);
    for(let j=0;j<r.inner.length;j++){ const X=r.inner[j].X; let t=0; for(let m=0;m<nz;m++) t+=X[m]*z[m]; e[j]=r.inner[j].w*Math.exp(t); c+=e[j]; }
    D+=r.W*Math.log1p(c); mu.fill(0);
    for(let j=0;j<r.inner.length;j++){ const pj=e[j]/(1+c), X=r.inner[j].X; for(let m=0;m<nz;m++) mu[m]+=pj*X[m];
      if(H){ const f=r.W*pj; for(let m=0;m<nz;m++){ const fm=f*X[m]; if(fm===0) continue; for(let k=0;k<nz;k++) H[m*nz+k]+=fm*X[k]; } } }
    for(let m=0;m<nz;m++) g[m]+=r.W*mu[m];
    if(H) for(let m=0;m<nz;m++){ const fm=r.W*mu[m]; for(let k=0;k<nz;k++) H[m*nz+k]-=fm*mu[k]; } }
  return {D,g,H};
}
function newton(S,verbose){ const z=new Float64Array(S.nz); let last;
  for(let it=0;it<40;it++){ const {D,g,H}=evalD(S,z,true); let gn=0; for(const v of g) gn=Math.max(gn,Math.abs(v)); last={D,gn,it};
    if(verbose) console.log(`   it ${it} D=${D.toPrecision(17)} |grad|_inf=${gn.toExponential(2)}`);
    if(gn<3e-15&&it>0) break; const step=solveLin(H,Float64Array.from(g),S.nz); for(let m=0;m<S.nz;m++) z[m]-=step[m]; }
  return {z,...last}; }
// pointwise evaluation of a, b, c=T(AB), H, and the marginal integrals of G=A B H for a solved z
function funcs(S,z){ const {d}=S, G=S.G, q=S.q, tmp=new Float64Array(d+1);
  const a=x=>{ leg(d,2*x-1,tmp,0); let t=0; for(let k=1;k<=d;k++) t+=z[k-1]*tmp[k]; return t; };
  const b=(y,side)=>{ const L=side?side==='L':y<0.5; let t=0; if(L){ leg(d,4*y-1,tmp,0); for(let k=0;k<=d;k++) t+=z[d+k]*tmp[k]; } else { leg(d,4*y-3,tmp,0); for(let k=0;k<=d;k++) t+=z[2*d+1+k]*tmp[k]; } return t; };
  const quad=(f,lo,hi)=>{ if(hi<=lo) return 0; let t=0; for(let j=0;j<q;j++) t+=G.w[j]*f((lo+hi)/2+G.x[j]*(hi-lo)/2); return t*(hi-lo)/2; };
  const c=s=>{ // (1/2) int A(x) B((s+x)/2) dx over x in [0,1] cap [-s,2-s], split where (s+x)/2 = 1/2
    const lo=Math.max(0,-s), hi=Math.min(1,2-s), mid=Math.min(Math.max(1-s,lo),hi);
    return 0.5*(quad(x=>Math.exp(a(x)+b((s+x)/2,'L')),lo,mid)+quad(x=>Math.exp(a(x)+b((s+x)/2,'R')),mid,hi)); };
  const Hf=s=>1/(1+c(s));
  const R=x=>{ const A=Math.exp(a(x)); // int_0^1 B(y) H(2y-x) dy, split at y = x/2, 1/2, (1+x)/2
    return A*(quad(y=>Math.exp(b(y,'L'))*Hf(2*y-x),0,x/2)+quad(y=>Math.exp(b(y,'L'))*Hf(2*y-x),x/2,0.5)+quad(y=>Math.exp(b(y,'R'))*Hf(2*y-x),0.5,(1+x)/2)+quad(y=>Math.exp(b(y,'R'))*Hf(2*y-x),(1+x)/2,1)); };
  const C=(y,side)=>{ const B=Math.exp(b(y,side)); // int_0^1 A(x) H(2y-x) dx, split at x = 2y-1 and x = 2y
    const p1=Math.min(Math.max(2*y-1,0),1), p2=Math.min(Math.max(2*y,0),1);
    return B*(quad(x=>Math.exp(a(x))*Hf(2*y-x),0,p1)+quad(x=>Math.exp(a(x))*Hf(2*y-x),p1,p2)+quad(x=>Math.exp(a(x))*Hf(2*y-x),p2,1)); };
  return {a,b,c,Hf,R,C}; }
module.exports={gauss,leg,solveLin,setup,evalD,newton,funcs};
if(require.main===module){
  const runs=[[0,16],[1,16],[2,16],[3,16],[4,20],[6,24],[8,32],[12,40],[16,48],[20,56]];
  console.log('degree d, nodes q, dual value D, exp(D), Newton iterations, final |grad|');
  let lastS,lastZ;
  for(const [d,q] of runs){ const S=setup(d,q); const r=newton(S,false); console.log(`d=${d} q=${q}  D=${r.D.toFixed(15)}  exp=${Math.exp(r.D).toFixed(15)}  its=${r.it} grad=${r.gn.toExponential(1)}`); lastS=S; lastZ=r.z; }
  // diagnostics on the last solution
  const F=funcs(lastS,lastZ); const d=lastS.d;
  let asym=0; for(let k=1;k<=d;k+=2) asym=Math.max(asym,Math.abs(lastZ[k-1]));
  let bsym=0; for(let k=0;k<=d;k++) bsym=Math.max(bsym,Math.abs(lastZ[d+k]-(k%2?-1:1)*lastZ[2*d+1+k]));
  console.log(`symmetry found without imposing it: max|odd coeff of a|=${asym.toExponential(2)}  max|bL_k-(-1)^k bR_k|=${bsym.toExponential(2)}`);
  let eR=0,eC=0,gmin=Infinity,gmax=0,fmax=0,fargmax=0,hmin=1; const M=200;
  for(let i=0;i<=M;i++){ const x=i/M; eR=Math.max(eR,Math.abs(F.R(x)-1)); const y=i/M; eC=Math.max(eC,Math.abs(F.C(y,y<0.5?'L':'R')-1)); if(i===M/2) eC=Math.max(eC,Math.abs(F.C(0.5,'L')-1)); }
  for(let i=0;i<=300;i++){ const s=-1+3*i/300; const h=F.Hf(s); const f=1-h; if(f>fmax){fmax=f;fargmax=s;} hmin=Math.min(hmin,h); }
  for(let i=0;i<=200;i++) for(let j=0;j<=200;j++){ const x=i/200,y=j/200; const g=Math.exp(F.a(x)+F.b(y,j<100?'L':'R'))*F.Hf(2*y-x); gmin=Math.min(gmin,g); gmax=Math.max(gmax,g); }
  let Amin=Infinity,Amax=0,Bmin=Infinity,Bmax=0; for(let i=0;i<=400;i++){ const t=i/400; const A=Math.exp(F.a(t)),B=Math.exp(F.b(t,i<200?'L':'R')); Amin=Math.min(Amin,A);Amax=Math.max(Amax,A);Bmin=Math.min(Bmin,B);Bmax=Math.max(Bmax,B); }
  const eps=Math.max(eR,eC);
  console.log(`sampled sup residuals: rows ${eR.toExponential(2)}, columns ${eC.toExponential(2)} (score residual is 0 by construction)`);
  console.log(`sampled: max score density ${fmax.toFixed(12)} at s=${fargmax.toFixed(3)};  G range [${gmin.toFixed(12)}, ${gmax.toFixed(12)}];  min H=${hmin.toFixed(6)}`);
  console.log(`gauge int a=0: A range [${Amin.toFixed(4)}, ${Amax.toFixed(4)}], B range [${Bmin.toFixed(4)}, ${Bmax.toFixed(4)}], H range [${hmin.toFixed(4)}, 1]`);
  console.log(`(21) with eps=${eps.toExponential(2)}: gap <= (9/g0+75/(4 h0)) eps^2 = ${((9/gmin+75/(4*hmin))*eps*eps).toExponential(2)}  (double-precision evaluation of D itself is only good to ~1e-15)`);
}
