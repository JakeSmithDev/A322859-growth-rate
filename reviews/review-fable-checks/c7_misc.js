// Check 7 (referee): (a) the discretisation estimate (6) and the two limits (7) for a non-constant
// Lipschitz target; (b) the duality identity (19) for arbitrary positive A, B, H and a feasible g;
// (c) the kernel identity sum_k K(z-k) = 1 and T1 = K; (d) the truncation and smoothing
// construction of Section 3 on a discretised unbounded density (exact marginals, T bounds).
const {gauss}=require('./c2_dual.js'); const G=gauss(40), TP=2*Math.PI;
const quad=(f,lo,hi)=>{ if(hi<=lo) return 0; let t=0; for(let j=0;j<40;j++) t+=G.w[j]*f((lo+hi)/2+G.x[j]*(hi-lo)/2); return t*(hi-lo)/2; };
const phi=w=>w>0?w*Math.log(w):0;
const g=(x,y)=>1+0.5*Math.cos(TP*x)*Math.cos(TP*y);
const Tg=s=>{ const lo=Math.max(0,-s), hi=Math.min(1,2-s); return 0.5*quad(x=>g(x,(s+x)/2),lo,hi); };
// (a)
const intPhiG=quad(x=>quad(y=>phi(g(x,y)),0,1),0,1);
const intVac=quad(s=>phi(1-Tg(s)),-1,0)+quad(s=>phi(1-Tg(s)),0,1)+quad(s=>phi(1-Tg(s)),1,2);
console.log('(a) g = 1 + 0.5 cos(2 pi x) cos(2 pi y):  int phi(g) =',intPhiG.toFixed(10),'  int phi(1-Tg) =',intVac.toFixed(10));
for(const n of [50,100,200,400,800]){ const sx=[]; for(let i=0;i<n;i++) sx.push((Math.sin(TP*(i+1)/n)-Math.sin(TP*i/n))/TP);
  const lam=new Float64Array(3*n); let s1=0; for(let i=0;i<n;i++) for(let j=0;j<n;j++){ const w=n*(1/(n*n)+0.5*sx[i]*sx[j]); lam[2*j-i+n]+=w; s1+=w*Math.log(n*w); }
  let err=0, s2=0; for(let k=0;k<3*n;k++){ err=Math.max(err,Math.abs(lam[k]-Tg((k-n)/n))); s2+=phi(1-lam[k]); }
  console.log(`    n=${n}: n*max_s|lambda_s - Tg(s/n)| = ${(n*err).toFixed(4)}   (1/n)sum w log(nw) - int phi(g) = ${(s1/n-intPhiG).toExponential(2)}   (1/n)sum phi(h_s) - int phi(1-Tg) = ${(s2/n-intVac).toExponential(2)}`); }
// (b)
{ const A=x=>1+0.3*x, Bf=y=>1.2+0.4*Math.sin(3*y), H=s=>0.6+0.1*Math.cos(s), Gf=(x,y)=>A(x)*Bf(y)*H(2*y-x);
  const i2=f=>quad(x=>quad(y=>f(x,y),0,0.5)+quad(y=>f(x,y),0.5,1),0,0.5)+quad(x=>quad(y=>f(x,y),0,0.5)+quad(y=>f(x,y),0.5,1),0.5,1);
  const i1s=f=>quad(f,-1,0)+quad(f,0,1)+quad(f,1,2);
  const D=-1-quad(x=>Math.log(A(x)),0,1)-quad(y=>Math.log(Bf(y)),0,1)-i1s(s=>Math.log(H(s)))+i2(Gf)+i1s(H)-3;
  const Phi=-intPhiG-1-intVac; const d=(u,v)=>(u>0?u*Math.log(u/v):0)-u+v;
  const rhs=i2((x,y)=>d(g(x,y),Gf(x,y)))+i1s(s=>d(1-Tg(s),H(s)));
  console.log(`(b) identity (19): D - Phi(g) = ${(D-Phi).toFixed(12)}   int d(g,G) + int d(1-Tg,H) = ${rhs.toFixed(12)}   difference ${(D-Phi-rhs).toExponential(2)}`); }
// (c)
{ const K=z=>z<=-1||z>=2?0:z<0?(1+z)/2:z<=1?0.5:(2-z)/2; let e=0; for(let t=0;t<1000;t++){ const z=Math.random()*7-3; let s=0; for(let k=-12;k<=12;k++) s+=K(z-k); e=Math.max(e,Math.abs(s-1)); }
  let e2=0; for(let t=0;t<=300;t++){ const s=-1+3*t/300; const lo=Math.max(0,-s), hi=Math.min(1,2-s); e2=Math.max(e2,Math.abs(0.5*Math.max(0,hi-lo)-K(s))); }
  console.log(`(c) max|sum_k K(z-k) - 1| over 1000 random z = ${e.toExponential(2)};  max|T1 - K| = ${e2.toExponential(2)}`); }
// (d) Section 3 on an N x N step density built from an unbounded finite-entropy feasible density:
//     g0 = (1-d0) * [ (1/4) x^(-1/2) y^(-1/2) mixed to keep Tg<=1 ] ... we simply take a step density with large spikes.
{ const N=240; const cell=(f)=>{ const a=new Float64Array(N*N); for(let i=0;i<N;i++) for(let j=0;j<N;j++) a[i*N+j]=f(i,j); return a; };
  // spiky density with uniform marginals: permutation-like ridges. start from ridge matrix then Sinkhorn to uniform marginals.
  let m=cell((i,j)=>0.2+((j===(7*i+3)%N)?40:0)+((j===(N-1-i))?25:0)); for(let it=0;it<2000;it++){ for(let i=0;i<N;i++){ let s=0; for(let j=0;j<N;j++) s+=m[i*N+j]; for(let j=0;j<N;j++) m[i*N+j]*=N/s; } for(let j=0;j<N;j++){ let s=0; for(let i=0;i<N;i++) s+=m[i*N+j]; for(let i=0;i<N;i++) m[i*N+j]*=N/s; } }
  // exact T of a step density at the knots s = k/N: 1 - T = sum_k h_k K(.) form => T at s=k'/N equals sum over labels of mass * K(k'-k)
  const Tstep=a=>{ const occ=new Float64Array(3*N+4); for(let i=0;i<N;i++) for(let j=0;j<N;j++) occ[2*j-i+N]+=a[i*N+j]/N; // occ_k = sum of cell masses * N = "1-h_k"
    const out=new Float64Array(3*N+4); const K=z=>z<=-1||z>=2?0:z<0?(1+z)/2:z<=1?0.5:(2-z)/2; for(let kk=0;kk<3*N+4;kk++){ let s=0; for(let k=Math.max(0,kk-2);k<=Math.min(3*N+3,kk+1);k++) s+=occ[k]*K(kk-k); out[kk]=s; } return out; }; // piecewise linear between knots, so max is at a knot
  const maxOf=a=>{ let v=-Infinity; for(const t of a) v=Math.max(v,t); return v; }, minOf=a=>{ let v=Infinity; for(const t of a) v=Math.min(v,t); return v; };
  let T0=Tstep(m); const sc=maxOf(T0); console.log(`(d) spiky step density: max g=${maxOf(m).toFixed(2)}, max Tg=${sc.toFixed(3)} (rescaled by mixing if >1)`);
  if(sc>1){ const th=0.999/(sc); // mix with uniform to make it feasible: g <- th*g + (1-th)
    m=m.map(v=>th*v+(1-th)); T0=Tstep(m); }
  const delta=0.1; let gd=m.map(v=>(1-delta)*v+delta); const Tgd=Tstep(gd); console.log(`    after delta-mixing (delta=${delta}): min g=${minOf(gd).toFixed(3)} (>= delta), max Tg=${maxOf(Tgd).toFixed(4)} (<= 1-delta/2 = ${1-delta/2})`);
  for(const M of [5,10,20]){ const p=gd.map(v=>Math.min(v,M)); const R=new Float64Array(N), C=new Float64Array(N); let d=0; for(let i=0;i<N;i++) for(let j=0;j<N;j++){ const e=(gd[i*N+j]-p[i*N+j])/N; R[i]+=e; C[j]+=e; d+=e/N; }
    const u=new Float64Array(N*N); for(let i=0;i<N;i++) for(let j=0;j<N;j++) u[i*N+j]=p[i*N+j]+R[i]+C[j]-d; let mr=0; for(let i=0;i<N;i++){ let s=0,t=0; for(let j=0;j<N;j++){ s+=u[i*N+j]/N; t+=u[j*N+i]/N; } mr=Math.max(mr,Math.abs(s-1),Math.abs(t-1)); }
    let l1=0; for(let e=0;e<N*N;e++) l1+=Math.abs(gd[e]-u[e])/(N*N); const Tu=Tstep(u);
    console.log(`    truncation M=${M}: d=${d.toFixed(5)}  marginal error=${mr.toExponential(1)}  u in [${minOf(u).toFixed(4)}, ${maxOf(u).toFixed(3)}] (claimed [delta/2, M+2] once d<=delta/2)  ||g-u||_1=${l1.toFixed(5)} <= 4d=${(4*d).toFixed(5)}  max Tu=${maxOf(Tu).toFixed(5)} <= max Tg + 3d/2 = ${(maxOf(Tgd)+1.5*d).toFixed(5)}`);
    if(M===10){ // smoothing by wrapped translates with eps = w/N (average over the (w+1)^2 integer shifts 0..w is a Riemann version; use exact box average over shifts in [0,eps]^2 via cell overlap weights)
      const Bq=maxOf(u); for(const wdt of [4,12]){ const eps=wdt/N; // v cell value = average of u over shifts (a,c) in [0,eps]^2 -> convolution with triangle-like weights; approximate by averaging integer shifts 0..wdt with trapezoid weights
        const wt=[]; for(let a=0;a<=wdt;a++) wt.push((a===0||a===wdt)?0.5/wdt:1/wdt);
        const v=new Float64Array(N*N); for(let a=0;a<=wdt;a++) for(let c=0;c<=wdt;c++){ const ww=wt[a]*wt[c]; for(let i=0;i<N;i++){ const ii=((i-a)%N+N)%N; for(let j=0;j<N;j++) v[i*N+j]+=ww*u[ii*N+((j-c)%N+N)%N]; } }
        let mv=0; for(let i=0;i<N;i++){ let s=0,t=0; for(let j=0;j<N;j++){ s+=v[i*N+j]/N; t+=v[j*N+i]/N; } mv=Math.max(mv,Math.abs(s-1),Math.abs(t-1)); }
        const Tv=Tstep(v); // fbar(s) = mean over shifts of Tu(s + a - 2c) at knots
        let dev=0; for(let kk=0;kk<3*N+4;kk++){ let fb=0; for(let a=0;a<=wdt;a++) for(let c=0;c<=wdt;c++){ const idx=kk+a-2*c; fb+=wt[a]*wt[c]*((idx>=0&&idx<3*N+4)?Tu[idx]:0); } dev=Math.max(dev,Math.abs(Tv[kk]-fb)); }
        let e1=0,e2=0; for(let e=0;e<N*N;e++){ e1+=phi(v[e])/(N*N); e2+=phi(u[e])/(N*N); }
        console.log(`    smoothing eps=${eps.toFixed(4)}: marginal error=${mv.toExponential(1)}  max|Tv - fbar|=${dev.toFixed(5)} <= 3 B eps=${(3*Bq*eps).toFixed(4)}  max Tv=${maxOf(Tv).toFixed(5)}  int phi(v)=${e1.toFixed(5)} <= int phi(u)=${e2.toFixed(5)}`); } } } }
