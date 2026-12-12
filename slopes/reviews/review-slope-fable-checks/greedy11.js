// Referee simulation of the weighted greedy process of Sections 4-5 for labels sigma(i,j)=j-i  (the (1,1) case).
// Weights: discrete near-optimal product weights w_ij = a_i b_j h_{j-i}/n (row/col sums 1), so central label has lambda ~ 0.73.
// Reports max |Z(k)/n-1|, E_k = max_v |D_v(k)-lambda_v|, log(path prob) versus the deterministic prediction,
// candidate counts N_ij(m) and whether the switch completion ends in a valid permutation.
const n=+process.argv[2]||600, seed=+process.argv[3]||1;
let st=seed>>>0; const rnd=()=>{st=(st+0x6D2B79F5)>>>0; let t=st; t=Math.imul(t^(t>>>15),t|1); t^=t+Math.imul(t^(t>>>7),t|61); return ((t^(t>>>14))>>>0)/4294967296;};
const L=Math.log(n), r=Math.ceil(n/(L*L)), m=n-r, off=n; // label index = j-i+off in [1,2n-1]
// --- weights
let a=new Float64Array(n).fill(1), b=new Float64Array(n).fill(1), h=new Float64Array(2*n+1).fill(1);
for(let it=0;it<400;it++){
  const c=new Float64Array(2*n+1);
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)c[j-i+off]+=a[i]*b[j]/n;
  for(let k=0;k<=2*n;k++)h[k]=1/(1+c[k]);
  for(let i=0;i<n;i++){let s=0;for(let j=0;j<n;j++)s+=b[j]*h[j-i+off];a[i]=n/s;}
  for(let j=0;j<n;j++){let s=0;for(let i=0;i<n;i++)s+=a[i]*h[j-i+off];b[j]=n/s;}
}
const w=new Float64Array(n*n), lam=new Float64Array(2*n+1);
let rowErr=0, wmin=1e9, wmax=0, sumWlog=0;
for(let i=0;i<n;i++){let s=0;for(let j=0;j<n;j++){const x=a[i]*b[j]*h[j-i+off]/n; w[i*n+j]=x; s+=x; lam[j-i+off]+=x; if(x<wmin)wmin=x; if(x>wmax)wmax=x; sumWlog+=x*Math.log(n*x);} rowErr=Math.max(rowErr,Math.abs(s-1));}
let colErr=0; for(let j=0;j<n;j++){let s=0;for(let i=0;i<n;i++)s+=w[i*n+j]; colErr=Math.max(colErr,Math.abs(s-1));}
let lamMax=0, sumPhi=0; for(let k=0;k<=2*n;k++){ if(lam[k]>lamMax)lamMax=lam[k]; const v=1-lam[k]; sumPhi+=v>0?v*Math.log(v):0; }
console.log(`n=${n} r=${r} m=${m}  row/col sum error ${rowErr.toExponential(1)}/${colErr.toExponential(1)}  n*w in [${(n*wmin).toFixed(3)},${(n*wmax).toFixed(3)}]  max lambda=${lamMax.toFixed(4)}`);
console.log(`target value  -1 - (1/n)sum w log(nw) - (1/n) sum phi(1-lambda) = ${(-1-sumWlog/n-sumPhi/n).toFixed(6)}   (continuum V = -0.422428)`);
// --- process
const rowFree=new Uint8Array(n).fill(1), colFree=new Uint8Array(n).fill(1), labFree=new Uint8Array(2*n+1).fill(1);
const colOf=new Int32Array(n).fill(-1), rowOf=new Int32Array(n).fill(-1);
let logpi=0, pred=0, maxZdev=0, maxE=0, stuck=-1;
const wt=new Float64Array(n*n);
for(let k=0;k<m;k++){
  const q=1-k/n; let Z=0;
  const qs=new Float64Array(2*n+1); for(let s=0;s<=2*n;s++)qs[s]=1-k*lam[s]/n;
  const measure=(k%Math.max(1,Math.floor(n/25))===0)||k===m-1;
  let Drow, Dcol, Dlab; if(measure){Drow=new Float64Array(n);Dcol=new Float64Array(n);Dlab=new Float64Array(2*n+1);}
  for(let i=0;i<n;i++){ const ri=rowFree[i]; for(let j=0;j<n;j++){ const s=j-i+off; const cj=colFree[j], ls=labFree[s]; const x=w[i*n+j];
      if(ri&&cj&&ls){ const y=x/(q*q*qs[s]); wt[i*n+j]=y; Z+=y; } else wt[i*n+j]=0;
      if(measure){ if(cj&&ls)Drow[i]+=x/(q*qs[s]); if(ri&&ls)Dcol[j]+=x/(q*qs[s]); if(ri&&cj)Dlab[s]+=x/(q*q); } } }
  if(!(Z>0)){stuck=k;break;}
  if(measure){ let E=0; for(let i=0;i<n;i++){E=Math.max(E,Math.abs(Drow[i]-1),Math.abs(Dcol[i]-1));} for(let s=0;s<=2*n;s++)E=Math.max(E,Math.abs(Dlab[s]-lam[s])); if(E>maxE)maxE=E;
    if(k%Math.max(1,Math.floor(n/5))===0||k===m-1) console.log(`  k=${k} (q=${q.toFixed(3)})  Z/n-1=${(Z/n-1).toExponential(2)}  E_k=${E.toFixed(4)}`); }
  maxZdev=Math.max(maxZdev,Math.abs(Z/n-1));
  let u=rnd()*Z, e=-1; for(let idx=0;idx<n*n;idx++){ const y=wt[idx]; if(y>0){u-=y; if(u<=0){e=idx;break;}} }
  if(e<0){ for(let idx=n*n-1;idx>=0;idx--) if(wt[idx]>0){e=idx;break;} }
  const i=(e/n)|0, j=e%n, s=j-i+off;
  logpi+=Math.log(wt[e]/Z);
  // deterministic prediction for this step: (1/n) sum_e w_e c_e^{(k)} - 2 log n - 2 log q
  let mean=0; for(let t=0;t<=2*n;t++) if(lam[t]>0) mean-=lam[t]*Math.log(qs[t]);
  pred+=(sumWlog+mean)/n-2*Math.log(n)-2*Math.log(q);
  rowFree[i]=0; colFree[j]=0; labFree[s]=0; colOf[i]=j; rowOf[j]=i;
}
if(stuck>=0){ console.log(`PROCESS STUCK at step ${stuck} < m`); process.exit(0); }
console.log(`reached m=${m} choices. max_k |Z/n-1| = ${maxZdev.toExponential(2)}, max sampled E_k = ${maxE.toFixed(4)} (stop threshold 1/2)`);
console.log(`log(path prob)/n = ${(logpi/n).toFixed(5)}, deterministic prediction/n = ${(pred/n).toFixed(5)}, difference/n = ${((logpi-pred)/n).toExponential(2)}`);
const asym=-2*n*Math.log(n)+3*n+sumWlog+sumPhi;
console.log(`asymptotic formula (-2n log n + 3n + sum w log(nw) + sum phi(1-lambda))/n = ${(asym/n).toFixed(5)}  [differs from the above by O(r log n / n) = ${(r*Math.log(n)/n).toFixed(3)}]`);
// --- candidates and completion
const freeRows=[],freeCols=[]; for(let i=0;i<n;i++){if(rowFree[i])freeRows.push(i); if(colFree[i])freeCols.push(i);}
function candidates(i,j){ const out=[]; for(let aa=0;aa<n;aa++){ const bb=colOf[aa]; if(bb<0||aa===i||bb===j)continue; const s1=bb-i+off, s2=j-aa+off; if(s1!==s2&&labFree[s1]&&labFree[s2])out.push(aa);} return out; }
let minN=1e9, sumN=0, cnt=0; for(let t=0;t<200;t++){ const i=Math.floor(rnd()*n), j=Math.floor(rnd()*n); const c=candidates(i,j).length; minN=Math.min(minN,c); sumN+=c; cnt++; }
for(const i of freeRows)for(const j of freeCols){ const c=candidates(i,j).length; minN=Math.min(minN,c); sumN+=c; cnt++; }
console.log(`candidate counts N_ij(m) over ${cnt} pairs (200 random + all free pairs): min ${minN}, mean ${(sumN/cnt).toFixed(1)}  (n=${n}; need >= 5r = ${5*r})`);
let ok=true, minDuring=1e9;
for(let t=0;t<r;t++){ const i=freeRows[t], j=freeCols[t]; const c=candidates(i,j); minDuring=Math.min(minDuring,c.length); if(!c.length){ok=false; console.log('NO CANDIDATE at switch',t); break;}
  const aa=c[0], bb=colOf[aa]; labFree[bb-aa+off]=1; colOf[aa]=j; rowOf[j]=aa; colOf[i]=bb; rowOf[bb]=i; labFree[bb-i+off]=0; labFree[j-aa+off]=0; }
if(ok){ const seenC=new Uint8Array(n), seenS=new Uint8Array(2*n+1); let valid=true; for(let i=0;i<n;i++){ const j=colOf[i]; if(j<0||seenC[j]||seenS[j-i+off]){valid=false;break;} seenC[j]=1; seenS[j-i+off]=1; }
  console.log(`completion by ${r} switches: min candidates available during completion ${minDuring}; final permutation has all p(i)-i distinct: ${valid}`); }
