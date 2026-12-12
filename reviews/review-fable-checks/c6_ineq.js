// Check 6 (referee): exact tests, on simulated states, of the explicit-constant inequalities used in
// Sections 4.1-4.2 and 5.1, with NON-uniform weights from g(x,y) = 1 + 0.5 cos(2 pi x) cos(2 pi y)
// (uniform marginals, b=0.5, B=1.5, Tg <= 0.75 so gamma >= 0.2 for the n used).
// All conditional expectations are computed exactly from the current state (no sampling error).
// Inequalities are only claimed before the stop (E_k <= 1/2), so checks are made for k < tau.
const n=+(process.argv[2]||300), seed=+(process.argv[3]||7);
let st=seed>>>0||1; function rnd(){ st^=st<<13; st>>>=0; st^=st>>>17; st^=st<<5; st>>>=0; return st/4294967296; }
const L=Math.log(n), r=Math.ceil(n/(L*L)), m=n-r, NL=3*n, lab=(i,j)=>2*j-i+n, TP=2*Math.PI;
const w=new Float64Array(n*n); const sx=new Float64Array(n); for(let i=0;i<n;i++) sx[i]=(Math.sin(TP*(i+1)/n)-Math.sin(TP*i/n))/TP;
for(let i=0;i<n;i++) for(let j=0;j<n;j++) w[i*n+j]=n*(1/(n*n)+0.5*sx[i]*sx[j]);
let bmin=Infinity,Bmax=0; for(const v of w){ bmin=Math.min(bmin,n*v); Bmax=Math.max(Bmax,n*v); }
const lam=new Float64Array(NL); for(let i=0;i<n;i++) for(let j=0;j<n;j++) lam[lab(i,j)]+=w[i*n+j];
let lamMax=0; for(const v of lam) lamMax=Math.max(lamMax,v); const gamma=1-lamMax;
let rs=0; for(let i=0;i<n;i++){ let s=0; for(let j=0;j<n;j++) s+=w[i*n+j]; rs=Math.max(rs,Math.abs(s-1)); }
console.log(`n=${n} r=${r} m=${m}  n*w range [${bmin.toFixed(3)}, ${Bmax.toFixed(3)}]  max|row sum-1|=${rs.toExponential(1)}  max lambda=${lamMax.toFixed(4)} gamma=${gamma.toFixed(4)}`);
const B=Bmax, b=bmin;
const rowF=new Uint8Array(n).fill(1), colF=new Uint8Array(n).fill(1), labF=new Uint8Array(NL).fill(1), colOfRow=new Int32Array(n).fill(-1);
function state(k){ const q=1-k/n; const Dr=new Float64Array(n),Dc=new Float64Array(n),Ds=new Float64Array(NL); const p=new Float64Array(n*n); let Z=0;
  for(let i=0;i<n;i++) for(let j=0;j<n;j++){ const s=lab(i,j), qs=1-k*lam[s]/n, we=w[i*n+j];
    if(colF[j]&&labF[s]) Dr[i]+=we/(q*qs); if(rowF[i]&&labF[s]) Dc[j]+=we/(q*qs); if(rowF[i]&&colF[j]) Ds[s]+=we/(q*q);
    if(rowF[i]&&colF[j]&&labF[s]){ p[i*n+j]=we/(q*q*qs); Z+=p[i*n+j]; } }
  let E=0; for(let i=0;i<n;i++) E=Math.max(E,Math.abs(Dr[i]-1),Math.abs(Dc[i]-1)); for(let s=0;s<NL;s++) E=Math.max(E,Math.abs(Ds[s]-lam[s]));
  return {q,Dr,Dc,Ds,p,Z,E}; }
const pairs=[]; for(let t=0;t<12;t++) pairs.push([Math.floor(rnd()*n),Math.floor(rnd()*n)]);
const worst={eq10k:-1,eq10pos:0,id9:0,eq10:0,pair:0,eq11:0,incD:0,gainMin:Infinity,lossRatio:0,incN:0}; let tau=m, S=state(0), checked=0;
for(let k=0;k<m;k++){
  if(S.E>0.5){ tau=k; break; }
  const {q,Dr,Dc,Ds,p,Z,E}=S; checked++;
  // (9): Z = q^{-1} sum_{free rows} D_i, |Z/n-1| <= E_k
  let zr=0; for(let i=0;i<n;i++) if(rowF[i]) zr+=Dr[i]; worst.id9=Math.max(worst.id9,Math.abs(Z-zr/q)/Z); if(Math.abs(Z/n-1)>E+1e-12) console.log('VIOLATION (9) theta at k',k);
  // (10): |a_v - beta_v| <= 4E/(n q_v)
  const aR=new Float64Array(n),aC=new Float64Array(n),aS=new Float64Array(NL);
  for(let i=0;i<n;i++){ if(rowF[i]){ aR[i]=Dr[i]/(q*Z); { const t10=Math.abs(aR[i]-1/(n*q))/(4*E/(n*q)+1e-300); if(t10>worst.eq10){ worst.eq10=t10; worst.eq10k=k; } if(k>=1) worst.eq10pos=Math.max(worst.eq10pos,t10); } } if(colF[i]){ aC[i]=Dc[i]/(q*Z); { const t10=Math.abs(aC[i]-1/(n*q))/(4*E/(n*q)+1e-300); if(t10>worst.eq10){ worst.eq10=t10; worst.eq10k=k; } if(k>=1) worst.eq10pos=Math.max(worst.eq10pos,t10); } } }
  for(let s=0;s<NL;s++) if(labF[s]&&lam[s]>0){ const qs=1-k*lam[s]/n; aS[s]=Ds[s]/(qs*Z); { const t10=Math.abs(aS[s]-lam[s]/(n*qs))/(4*E/(n*qs)+1e-300); if(t10>worst.eq10){ worst.eq10=t10; worst.eq10k=k; } if(k>=1) worst.eq10pos=Math.max(worst.eq10pos,t10); } }
  // pair probability <= 2B/(n^2 q^3); (11) with the proof's explicit constant: |ratio-1| <= 8*(12E/(nq) + (6B+4)/(n^2 q^3))
  const bound11=8*(12*E/(n*q)+(6*B+4)/(n*n*q*q*q));
  for(let i=0;i<n;i++) for(let j=0;j<n;j++){ const s=lab(i,j), pe=p[i*n+j]/Z, qs=1-k*lam[s]/n, bi=1/(n*q), bs=lam[s]/(n*qs);
    worst.pair=Math.max(worst.pair,pe/(2*B/(n*n*q*q*q)));
    if(rowF[i]&&colF[j]){ const ratio=(1-aR[i]-aC[j]+pe)/((1-bi)*(1-bi)); worst.eq11=Math.max(worst.eq11,Math.abs(ratio-1)/bound11); }
    if(rowF[i]&&labF[s]){ const ratio=(1-aR[i]-aS[s]+pe)/((1-bi)*(1-bs)); worst.eq11=Math.max(worst.eq11,Math.abs(ratio-1)/bound11); }
    if(colF[j]&&labF[s]){ const ratio=(1-aC[j]-aS[s]+pe)/((1-bi)*(1-bs)); worst.eq11=Math.max(worst.eq11,Math.abs(ratio-1)/bound11); }
    if(rowF[i]&&colF[j]&&labF[s]){ const ratio=(1-aR[i]-aC[j]-aS[s]+2*pe)/((1-bi)*(1-bi)*(1-bs)); worst.eq11=Math.max(worst.eq11,Math.abs(ratio-1)/bound11); } }
  // Section 5.1 for a few (i,j): exact P(add) and exact expected loss
  for(const [i0,j0] of pairs){ let N=0, loss=0, add=0;
    for(let a=0;a<n;a++){ const bp=colOfRow[a]; if(bp<0||a===i0||bp===j0) continue; const s1=lab(i0,bp), s2=lab(a,j0); if(s1!==s2&&labF[s1]&&labF[s2]){ N++; loss+=aS[s1]+aS[s2]; } }
    for(let a=0;a<n;a++){ if(!rowF[a]||a===i0) continue; for(let bp=0;bp<n;bp++){ if(!colF[bp]||bp===j0) continue; const pe=p[a*n+bp]; if(pe===0) continue; const s1=lab(i0,bp), s2=lab(a,j0); if(s1!==s2&&labF[s1]&&labF[s2]) add+=pe/Z; } }
    if(k<Math.floor(n/10)) worst.gainMin=Math.min(worst.gainMin,add/(2*b/9)); if(N>0) worst.lossRatio=Math.max(worst.lossRatio,loss/(6*N/(n*gamma))); }
  // sample the next triple exactly
  let u=rnd()*Z, pick=-1; for(let e=0;e<n*n;e++){ if(p[e]===0) continue; u-=p[e]; if(u<=0){ pick=e; break; } } if(pick<0) for(let e=n*n-1;e>=0;e--) if(p[e]>0){ pick=e; break; }
  const pi=Math.floor(pick/n), pj=pick%n; rowF[pi]=0; colF[pj]=0; labF[lab(pi,pj)]=0; colOfRow[pi]=pj;
  const S2=state(k+1);
  // (12) increment of D_v: |Delta D_v| <= 72/(nq) + 3B/(n q^2)
  const incB=72/(n*q)+3*B/(n*q*q); for(let i=0;i<n;i++) worst.incD=Math.max(worst.incD,Math.abs(S2.Dr[i]-Dr[i])/incB,Math.abs(S2.Dc[i]-Dc[i])/incB); for(let s=0;s<NL;s++) worst.incD=Math.max(worst.incD,Math.abs(S2.Ds[s]-Ds[s])/incB);
  S=S2; }
console.log(`stop time tau=${tau} (m=${m}); inequalities checked at ${checked} steps with E_k<=1/2`);
console.log(`(9)  max relative error of identity Z = q^-1 sum D_i : ${worst.id9.toExponential(2)}`);
console.log(`(10) max |a_v-beta_v| / (4E_k/(n q_v))               : ${worst.eq10.toFixed(4)}   (must be <= 1)  [attained at k=${worst.eq10k}; over k>=1 only: ${worst.eq10pos.toFixed(4)}; E_0 is rounding noise]`);
console.log(`     max pair probability / (2B/(n^2 q^3))           : ${worst.pair.toFixed(4)}   (must be <= 1)`);
console.log(`(11) max |E[Y'/Y]-1| / 8(12E/(nq)+(6B+4)/(n^2q^3))   : ${worst.eq11.toFixed(4)}   (must be <= 1)`);
console.log(`(12) max |Delta D_v| / (72/(nq)+3B/(nq^2))           : ${worst.incD.toFixed(4)}   (must be <= 1)`);
console.log(`5.1  min P(add candidate)/(2b/9) for k<n/10          : ${worst.gainMin.toFixed(4)}   (must be >= 1)`);
console.log(`5.1  max E[loss]/(6N/(n gamma))                      : ${worst.lossRatio.toFixed(4)}   (must be <= 1)`);
