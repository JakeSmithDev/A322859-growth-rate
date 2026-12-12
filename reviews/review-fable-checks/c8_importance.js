// Check 8 (referee): end-to-end test of the "paths -> permutations" bookkeeping of Section 5.2 at small n.
// Run the Section 4 process (uniform weights) for all n steps with no stop. Every ordered sequence of the
// cells of a valid permutation is a possible path, so   a(n) * n! = E[ 1{process completes} / pi(path) ].
// A Monte Carlo estimate of the right side must therefore reproduce the exact a(n).
const exact={8:9064,10:500000,12:40738880,14:4572668112};
let st=2024; const rnd=()=>{ st^=st<<13; st>>>=0; st^=st>>>17; st^=st<<5; st>>>=0; return st/4294967296; };
for(const n of [8,10,12,14]){ const T=200000, lab=(i,j)=>2*j-i+n, lam=new Float64Array(3*n); for(let i=0;i<n;i++) for(let j=0;j<n;j++) lam[lab(i,j)]+=1/n;
  let lf=0; for(let i=2;i<=n;i++) lf+=Math.log(i); let sum=0, sum2=0, done=0; const p=new Float64Array(n*n);
  for(let t=0;t<T;t++){ const rowF=new Uint8Array(n).fill(1), colF=new Uint8Array(n).fill(1), labF=new Uint8Array(3*n).fill(1); let logpi=0, ok=true;
    for(let k=0;k<n;k++){ const q=1-k/n; let Z=0; for(let i=0;i<n;i++) for(let j=0;j<n;j++){ const s=lab(i,j); const v=(rowF[i]&&colF[j]&&labF[s])?(1/n)/(q*q*(1-k*lam[s]/n)):0; p[i*n+j]=v; Z+=v; }
      if(Z===0){ ok=false; break; } let u=rnd()*Z, pick=-1; for(let e=0;e<n*n;e++){ if(p[e]===0) continue; u-=p[e]; pick=e; if(u<=0) break; }
      logpi+=Math.log(p[pick]/Z); const i=Math.floor(pick/n), j=pick%n; rowF[i]=0; colF[j]=0; labF[lab(i,j)]=0; }
    if(ok){ done++; const wgt=Math.exp(-logpi-lf); sum+=wgt; sum2+=wgt*wgt; } }
  const mean=sum/T, se=Math.sqrt((sum2/T-mean*mean)/T);
  console.log(`n=${n}: completed ${done}/${T} runs;  estimate of a(n) = ${mean.toFixed(0)} +- ${se.toFixed(0)}   exact a(n) = ${exact[n]}   (deviation ${((mean-exact[n])/se).toFixed(2)} standard errors)`); }
