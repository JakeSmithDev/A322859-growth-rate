// Check 3 (referee): simulate the Section 4 weighted greedy process on the A322859 board with the
// uniform target g=1 (w_e = 1/n, lambda_s = #cells with label s / n <= 1/2), exactly as defined:
// choose triple e with probability w_e Y_e(k)/Z(k), Y_e = prod_{v in e} I_v/q_v(k).
// Reports E_k = max_v |D_v(k)-lambda_v| at checkpoints, Z(k)/n, log(path probability) against the
// m-step prediction, the candidate counts N_ij(m) of Section 5.1 over all free pairs, and then
// performs the r switches and verifies the resulting permutation.
const n=+(process.argv[2]||1000), seed=+(process.argv[3]||1);
let st=seed>>>0||1; function rnd(){ st^=st<<13; st>>>=0; st^=st>>>17; st^=st<<5; st>>>=0; return st/4294967296; }
const L=Math.log(n), r=Math.ceil(n/(L*L)), m=n-r, NL=3*n; const lab=(i,j)=>2*j-i+n;
const lam=new Float64Array(NL); for(let i=0;i<n;i++) for(let j=0;j<n;j++) lam[lab(i,j)]+=1/n;
const rowFree=new Uint8Array(n).fill(1), colFree=new Uint8Array(n).fill(1), labFree=new Uint8Array(NL).fill(1);
const cnt=new Int32Array(NL); for(let i=0;i<n;i++) for(let j=0;j<n;j++) cnt[lab(i,j)]++;
const freeRows=[...Array(n).keys()], freeCols=[...Array(n).keys()];
const colOfRow=new Int32Array(n).fill(-1), rowOfCol=new Int32Array(n).fill(-1);
let lamMax=0; for(const v of lam) lamMax=Math.max(lamMax,v);
function Ek(k){ const q=1-k/n; let E=0;
  const Dr=new Float64Array(n), Dc=new Float64Array(n), Ds=new Float64Array(NL);
  for(let i=0;i<n;i++) for(let j=0;j<n;j++){ const s=lab(i,j), qs=1-k*lam[s]/n, w=1/n;
    if(colFree[j]&&labFree[s]) Dr[i]+=w/(q*qs); if(rowFree[i]&&labFree[s]) Dc[j]+=w/(q*qs); if(rowFree[i]&&colFree[j]) Ds[s]+=w/(q*q); }
  for(let i=0;i<n;i++){ E=Math.max(E,Math.abs(Dr[i]-1),Math.abs(Dc[i]-1)); } for(let s=0;s<NL;s++) E=Math.max(E,Math.abs(Ds[s]-lam[s]));
  return E; }
let logpi=0, pred=0, maxTheta=0; const report=[];
for(let k=0;k<m;k++){
  const q=1-k/n; let Zs=0; for(let s=0;s<NL;s++) if(labFree[s]&&cnt[s]>0) Zs+=cnt[s]/(1-k*lam[s]/n);
  const Z=Zs/(n*q*q); maxTheta=Math.max(maxTheta,Math.abs(Z/n-1));
  if(k%Math.max(1,Math.floor(m/12))===0||k===m-1) report.push([k,Ek(k),Z/n]);
  // rejection sampling: uniform (free row, free col); accept iff label free, with prob gam/q_s, gam = 1-k*lamMax/n <= q_s
  const gam=1-k*lamMax/n; let i,j,s;
  for(;;){ i=freeRows[Math.floor(rnd()*freeRows.length)]; j=freeCols[Math.floor(rnd()*freeCols.length)]; s=lab(i,j); if(!labFree[s]) continue; if(rnd()<gam/(1-k*lam[s]/n)) break; }
  const qs=1-k*lam[s]/n; logpi+=Math.log((1/n)/(q*q*qs)/Z);
  // prediction for this step from Section 5.2: (1/n) sum_e w_e c_e^{(k)} - log n - 2 log q - log n, c = log(n w_e) - log q_s = -log q_s
  let mean=0; for(let t=0;t<NL;t++) if(lam[t]>0) mean-=lam[t]*Math.log(1-k*lam[t]/n)/n; pred+=mean-2*Math.log(n)-2*Math.log(q);
  // occupy
  for(const jj of freeCols) cnt[lab(i,jj)]--; rowFree[i]=0; freeRows.splice(freeRows.indexOf(i),1);
  for(const ii of freeRows) cnt[lab(ii,j)]--; colFree[j]=0; freeCols.splice(freeCols.indexOf(j),1);
  labFree[s]=0; colOfRow[i]=j; rowOfCol[j]=i;
}
report.push([m,Ek(m),NaN]);
console.log(`n=${n} seed=${seed}  r=${r} m=${m}  max lambda=${lamMax.toFixed(4)}`);
for(const [k,E,z] of report) console.log(`  k=${k}  E_k=${E.toFixed(4)}  Z(k)/n=${isNaN(z)?'-':z.toFixed(4)}`);
console.log(`  max_k |Z(k)/n - 1| = ${maxTheta.toFixed(4)}   (n^(-1/4) = ${Math.pow(n,-0.25).toFixed(4)})`);
let Bn=-2*n*Math.log(n)+3*n; for(let s=0;s<NL;s++){ const h=1-lam[s]; if(h>0&&h<1) Bn+=h*Math.log(h); }
console.log(`  log(path prob)=${logpi.toFixed(2)}  m-step prediction=${pred.toFixed(2)}  diff=${(logpi-pred).toFixed(2)} (n^(2/3)=${Math.pow(n,2/3).toFixed(1)})   asymptotic B_n=${Bn.toFixed(2)}, (logpi-B_n)/n=${((logpi-Bn)/n).toFixed(4)} [expected O(r log n / n)=${(r*L/n).toFixed(3)}]`);
// Section 5.1 candidates for every (free row, free col) pair
function candidates(i,j){ const out=[]; for(let a=0;a<n;a++){ const bp=colOfRow[a]; if(bp<0||a===i||bp===j) continue; const s1=lab(i,bp), s2=lab(a,j); if(s1!==s2&&labFree[s1]&&labFree[s2]) out.push(a); } return out; }
let minN=Infinity; for(const i of freeRows) for(const j of freeCols) minN=Math.min(minN,candidates(i,j).length);
console.log(`  min over the ${freeRows.length}x${freeCols.length} free pairs of N_ij(m) = ${minN}  (n=${n}; need > 5r = ${5*r})`);
// r switches, fixed orders
const partial=Int32Array.from(colOfRow), pairList=[]; let ok=true; const fr=[...freeRows].sort((x,y)=>x-y), fc=[...freeCols].sort((x,y)=>x-y);
for(let t=0;t<r;t++){ const i=fr[t], j=fc[t]; const c=candidates(i,j); if(!c.length){ ok=false; console.log('  switch failed at',t); break; }
  const a=c[0], bp=colOfRow[a]; pairList.push([i,j]); labFree[lab(a,bp)]=1; colOfRow[i]=bp; rowOfCol[bp]=i; colOfRow[a]=j; rowOfCol[j]=a; labFree[lab(i,bp)]=0; labFree[lab(a,j)]=0; }
if(ok){ const seenC=new Uint8Array(n), seenS=new Uint8Array(NL); let valid=true; for(let i=0;i<n;i++){ const j=colOfRow[i]; if(j<0||seenC[j]||seenS[lab(i,j)]) valid=false; else { seenC[j]=1; seenS[lab(i,j)]=1; } }
  console.log(`  after ${r} switches: full permutation with all 2p(i)-i distinct? ${valid}`);
  // inverse of Section 5.1: from the full matching and the r pairs only
  const back=Int32Array.from(colOfRow), backRow=Int32Array.from(rowOfCol); for(let t=pairList.length-1;t>=0;t--){ const [i,j]=pairList[t]; const bp=back[i], a=backRow[j]; back[i]=-1; back[a]=bp; backRow[bp]=a; backRow[j]=-1; }
  let same=true; for(let i=0;i<n;i++) if(back[i]!==partial[i]) same=false; console.log(`  undoing the switches from (full matching, list of ${pairList.length} pairs) recovers the partial matching? ${same}`); }
