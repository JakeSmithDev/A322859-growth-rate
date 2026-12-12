// Check 5 (referee): independent HIGH-PRECISION evaluation of V, to test the 27-digit interval of
// Section 6.4 (whose witness and verifier are not in the snapshot).
// Method: 320-bit fixed-point BigInt arithmetic. Same reduced dual (20), same no-symmetry basis as
// c2_dual.js. Start from the double-precision Newton solution, then refine with the double Hessian
// and the high-precision gradient until the gradient is ~1e-60. D(a,b) >= V for every (a,b)
// (identity (19)), and V >= D - (9/g0 + 75/(4 h0)) eps^2 by (21), eps = sup marginal residual
// (score residual is exactly 0 because H := 1/(1+T(AB))).
// NOT a rigorous enclosure: quadrature error is controlled only by comparing (d,q) pairs and the
// residual sup norm is sampled, not enclosed.
const dual=require('./c2_dual.js');
const P=320n, ONE=1n<<P;
const abs=a=>a<0n?-a:a;
const mul=(a,b)=>(a*b)>>P;
const div=(a,b)=>(a<<P)/b;
function fromNum(x){ if(x===0) return 0n; let e=Math.floor(Math.log2(Math.abs(x)))-52, m=x/Math.pow(2,e);
  while(!Number.isInteger(m)){ e--; m=x/Math.pow(2,e); } const sh=P+BigInt(e); return sh>=0n?BigInt(m)<<sh:BigInt(m)>>(-sh); }
function toNum(a){ const neg=a<0n; if(neg) a=-a; const s=a.toString(2).length, shift=BigInt(Math.max(0,s-60)); const v=Number(a>>shift)*Math.pow(2,Number(shift)-Number(P)); return neg?-v:v; }
function toDec(a,digits){ const neg=a<0n; if(neg) a=-a; const sc=10n**BigInt(digits); const v=(a*sc+(ONE>>1n))>>P; let s=v.toString().padStart(digits+1,'0'); return (neg?'-':'')+s.slice(0,s.length-digits)+'.'+s.slice(s.length-digits); }
function fexp(x){ const K=24n; const y=x>>K; let term=ONE,sum=ONE; for(let i=1n;i<80n;i++){ term=mul(term,y)/i; if(abs(term)<=1n) break; sum+=term; } for(let i=0n;i<K;i++) sum=mul(sum,sum); return sum; }
function flog(x){ let y=fromNum(Math.log(toNum(x))); for(let it=0;it<4;it++){ const e=fexp(y); y+=div(2n*(x-e),x+e); } return y; }
function legHP(d,t){ const out=new Array(d+1); out[0]=ONE; if(d>=1) out[1]=t; for(let k=2;k<=d;k++) out[k]=(BigInt(2*k-1)*mul(t,out[k-1])-BigInt(k-1)*out[k-2])/BigInt(k); return out; }
function gaussHP(n){ const G=dual.gauss(n), x=[],w=[]; const N=BigInt(n);
  for(let i=0;i<n;i++){ let z=fromNum(G.x[i]),pp=0n; for(let it=0;it<5;it++){ const L=legHP(n,z); pp=div(N*(mul(z,L[n])-L[n-1]),mul(z,z)-ONE); z-=div(L[n],pp); }
    const L=legHP(n,z); pp=div(N*(mul(z,L[n])-L[n-1]),mul(z,z)-ONE); x.push(z); w.push(div(2n*ONE,mul(ONE-mul(z,z),mul(pp,pp)))); }
  return {x,w}; }
function setupHP(d,q){ const G=gaussHP(q), HALF=ONE>>1n, rows=[];
  for(let panel=-1;panel<=1;panel++) for(let o=0;o<q;o++){ const s=BigInt(panel)*ONE+HALF+(G.x[o]>>1n), W=G.w[o]>>1n, inner=[];
    const segs=panel===-1?[[-s,ONE,0]]:panel===0?[[0n,ONE-s,0],[ONE-s,ONE,1]]:[[0n,2n*ONE-s,1]];
    for(const [lo,hi,side] of segs) for(let j=0;j<q;j++){ const hw=(hi-lo)>>1n, x=((lo+hi)>>1n)+mul(G.x[j],hw), y=(s+x)>>1n;
      inner.push({w:mul(G.w[j],hw)>>1n, Pa:legHP(d,2n*x-ONE), Pb:legHP(d,side?4n*y-3n*ONE:4n*y-ONE), side}); }
    rows.push({W,inner}); }
  return {d,q,rows,G}; }
function evalHP(S,z){ const {d,rows}=S, nz=d+2*(d+1); let D=-ONE-((z[d]+z[2*d+1])>>1n); const g=new Array(nz).fill(0n); g[d]-=ONE>>1n; g[2*d+1]-=ONE>>1n;
  for(const r of rows){ let c=0n; const e=[];
    for(const nd of r.inner){ let t=0n; for(let k=1;k<=d;k++) t+=z[k-1]*nd.Pa[k]; const off=nd.side?2*d+1:d; for(let k=0;k<=d;k++) t+=z[off+k]*nd.Pb[k]; const ev=mul(nd.w,fexp(t>>P)); e.push(ev); c+=ev; }
    D+=mul(r.W,flog(ONE+c)); const inv=div(r.W,ONE+c);
    for(let j=0;j<r.inner.length;j++){ const nd=r.inner[j], pj=mul(e[j],inv); for(let k=1;k<=d;k++) g[k-1]+=mul(pj,nd.Pa[k]); const off=nd.side?2*d+1:d; for(let k=0;k<=d;k++) g[off+k]+=mul(pj,nd.Pb[k]); } }
  return {D,g}; }
function solveHP(d,q,log){ const Sd=dual.setup(d,q), r=dual.newton(Sd,false); const Hd=dual.evalD(Sd,r.z,true).H, nz=Sd.nz;
  const S=setupHP(d,q); let z=Array.from(r.z,fromNum), last;
  for(let it=0;it<12;it++){ last=evalHP(S,z); let gn=0n; for(const v of last.g) if(abs(v)>gn) gn=abs(v); const gnum=toNum(gn);
    if(log) console.log(`   refine ${it}: |grad|_inf=${gnum.toExponential(2)}  D=${toDec(last.D,45)}`);
    if(gnum<1e-70) break; const scale=gnum; const rhs=Float64Array.from(last.g,v=>toNum(v)/scale); const step=dual.solveLin(Float64Array.from(Hd),rhs,nz);
    const sc=fromNum(scale); for(let m=0;m<nz;m++) z[m]-=mul(fromNum(step[m]),sc); }
  return {S,z,D:last.D}; }
// high-precision pointwise functions for the residual check
function funcsHP(S,z){ const {d,G}=S, q=S.q;
  const a=x=>{ const L=legHP(d,2n*x-ONE); let t=0n; for(let k=1;k<=d;k++) t+=z[k-1]*L[k]; return t>>P; };
  const b=(y,side)=>{ const L=legHP(d,side?4n*y-3n*ONE:4n*y-ONE), off=side?2*d+1:d; let t=0n; for(let k=0;k<=d;k++) t+=z[off+k]*L[k]; return t>>P; };
  const quad=(f,lo,hi)=>{ if(hi<=lo) return 0n; const hw=(hi-lo)>>1n, mid=(lo+hi)>>1n; let t=0n; for(let j=0;j<q;j++) t+=mul(G.w[j],f(mid+mul(G.x[j],hw))); return mul(t,hw); };
  const clamp=(v,lo,hi)=>v<lo?lo:v>hi?hi:v;
  const c=s=>{ const lo=clamp(-s,0n,ONE), hi=clamp(2n*ONE-s,0n,ONE), mid=clamp(ONE-s,lo,hi);
    return (quad(x=>fexp(a(x)+b((s+x)>>1n,0)),lo,mid)+quad(x=>fexp(a(x)+b((s+x)>>1n,1)),mid,hi))>>1n; };
  const Hf=s=>div(ONE,ONE+c(s)); const HALF=ONE>>1n;
  const R=x=>{ const f0=y=>mul(fexp(b(y,0)),Hf(2n*y-x)), f1=y=>mul(fexp(b(y,1)),Hf(2n*y-x));
    return mul(fexp(a(x)),quad(f0,0n,x>>1n)+quad(f0,x>>1n,HALF)+quad(f1,HALF,(ONE+x)>>1n)+quad(f1,(ONE+x)>>1n,ONE)); };
  const C=(y,side)=>{ const p1=clamp(2n*y-ONE,0n,ONE), p2=clamp(2n*y,0n,ONE), f=x=>mul(fexp(a(x)),Hf(2n*y-x));
    return mul(fexp(b(y,side)),quad(f,0n,p1)+quad(f,p1,p2)+quad(f,p2,ONE)); };
  return {a,b,c,Hf,R,C}; }
// ---- self-tests of the arithmetic ----
{ const e1=fexp(ONE); console.log('self-test exp(1)      =',toDec(e1,60)); console.log('           reference  = 2.718281828459045235360287471352662497757247093699959574966968');
  console.log('self-test log(exp(1))-1 =',toNum(flog(e1)-ONE).toExponential(2));
  const G=gaussHP(40); let sw=0n, se=0n; for(let j=0;j<40;j++){ sw+=G.w[j]; se+=mul(G.w[j],fexp(G.x[j])); }
  console.log('self-test GL40: sum w - 2 =',toNum(sw-2n*ONE).toExponential(2),'  int_{-1}^{1} e^x - (e - 1/e) =',toNum(se-(e1-div(ONE,e1))).toExponential(2)); }
// ---- main ----
const configs=(process.argv[2]||'14:40,18:48,22:56,26:64').split(',').map(t=>t.split(':').map(Number));
const results=[];
for(const [d,q] of configs){ const t0=Date.now(); console.log(`d=${d} q=${q}`); const r=solveHP(d,q,true); results.push({d,q,...r});
  console.log(`   D_min(d=${d},q=${q}) = ${toDec(r.D,45)}   exp = ${toDec(fexp(r.D),45)}   [${((Date.now()-t0)/1000).toFixed(0)}s]`); }
for(let i=1;i<results.length;i++) console.log(`D(d=${results[i].d}) - D(d=${results[i-1].d}) = ${toNum(results[i].D-results[i-1].D).toExponential(3)}`);
const lo=fromDec('-0.242466474121626914440943029'), hi=fromDec('-0.242466474121626914440942909');
function fromDec(s){ const neg=s[0]==='-'; if(neg) s=s.slice(1); const [ip,fp]=s.split('.'); const v=(BigInt(ip+fp)<<P)/(10n**BigInt(fp.length)); return neg?-v:v; }
const best=results[results.length-1];
console.log(`claimed interval: [-0.242466474121626914440943029, -0.242466474121626914440942909]`);
console.log(`my best D        :  ${toDec(best.D,40)}`);
console.log(`D - lower = ${toNum(best.D-lo).toExponential(3)}   upper - D = ${toNum(hi-best.D).toExponential(3)}   inside? ${best.D>=lo&&best.D<=hi}`);
const rlo=fromDec('0.784690054561067457641304236'), rhi=fromDec('0.784690054561067457641304330'), rho=fexp(best.D);
console.log(`my exp(D)        :  ${toDec(rho,40)}   inside claimed rho interval? ${rho>=rlo&&rho<=rhi}`);
if(process.argv[3]!=='nores'){ // sampled marginal residuals for a mid-size configuration, in high precision
  const pick=results[Math.min(1,results.length-1)], F=funcsHP(pick.S,pick.z); let eR=0, eC=0; const M=16, t0=Date.now();
  for(let i=0;i<=M;i++){ const x=(BigInt(i)*ONE)/BigInt(M); eR=Math.max(eR,Math.abs(toNum(F.R(x)-ONE))); eC=Math.max(eC,Math.abs(toNum(F.C(x,i>=M/2?1:0)-ONE))); if(i===M/2) eC=Math.max(eC,Math.abs(toNum(F.C(x,0)-ONE))); }
  const eps=Math.max(eR,eC); console.log(`sampled sup marginal residual for d=${pick.d}: rows ${eR.toExponential(2)}, cols ${eC.toExponential(2)};  (21) gap <= ~50 eps^2 = ${(50*eps*eps).toExponential(2)}   [${((Date.now()-t0)/1000).toFixed(0)}s]`);
  console.log(`so (non-rigorously) V in [D_${pick.d} - gap, D_${pick.d}] with D_${pick.d} = ${toDec(pick.D,40)}`); }
