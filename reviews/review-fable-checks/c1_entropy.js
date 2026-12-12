// Check 1 (referee): brute-force a(n) from the definition, then test the EXACT (pre-asymptotic)
// form of the Section 2 entropy inequality:
//   log a(n) + log (2n)!  <=  sum_i H(p_i.) + 2n H(h/2n)
//        + sum_ij p_ij I2(p_ij) + sum_k h_k I1(h_k/2n)
// where I_d(w) = int_0^1 log(w + (1-w) u^d) du  (d=2 real rows, d=1 auxiliary rows).
// Also evaluates Phi(g_n) for the step density g_n = n p_ij and the chain (4) -> Phi(g_n).
const NMAX = +(process.argv[2] || 12);
function lgammaFact(m){ let s=0; for(let i=2;i<=m;i++) s+=Math.log(i); return s; }
function I1(w){ if(w<=0) return -1; if(w>=1) return 0; return -1 - w*Math.log(w)/(1-w); }
function I2(w){ if(w<=0) return -2; if(w>=1) return 0; const c=Math.sqrt(w/(1-w)); return -2 + 2*c*Math.atan(1/c); }
const phi = w => w>0 ? w*Math.log(w) : 0;
function K(z){ if(z<=-1||z>=2) return 0; if(z<0) return (1+z)/2; if(z<=1) return 0.5; return (2-z)/2; }
for(let n=1;n<=NMAX;n++){
  const usedV=new Uint8Array(n), usedS=new Uint8Array(3*n);
  const cnt=Array.from({length:n},()=>new Float64Array(n));
  function rec(i){ if(i===n) return 1; let tot=0;
    for(let v=0;v<n;v++){ if(usedV[v]) continue; const s=2*v-i+n; if(usedS[s]) continue;
      usedV[v]=1; usedS[s]=1; const c=rec(i+1); usedV[v]=0; usedS[s]=0; cnt[i][v]+=c; tot+=c; }
    return tot; }
  const a=rec(0);
  // marginals
  const p=cnt.map(r=>Array.from(r,c=>c/a));
  const h=new Float64Array(3*n).fill(1); // index k+n, k in [-n,2n-1]
  for(let i=0;i<n;i++) for(let j=0;j<n;j++) h[2*j-i+n]-=p[i][j];
  let Hreal=0, Dn=0, corrReal=0;
  for(let i=0;i<n;i++) for(let j=0;j<n;j++){ const q=p[i][j]; if(q>0){ Hreal-=q*Math.log(q); Dn+=q*Math.log(n*q)/n; corrReal+=q*I2(q);} }
  let Haux=0, corrAux=0, sumh=0, sumphi=0;
  for(let k=0;k<3*n;k++){ const hk=Math.max(h[k],0); sumh+=hk; const w=hk/(2*n); if(w>0){ Haux-=w*Math.log(w); corrAux+=hk*I1(w);} sumphi+=phi(hk); }
  const LHS=Math.log(a)+lgammaFact(2*n);
  const RHS=Hreal+2*n*Haux+corrReal+corrAux;
  // Phi(g_n): 1 - T g_n (s) = sum_k h_k K(ns-k), piecewise linear with knots at s = j/n. Integrate phi with Gauss-Legendre per knot interval.
  const gx=[-0.9061798459386640,-0.5384693101056831,0,0.5384693101056831,0.9061798459386640], gw=[0.2369268850561891,0.4786286704993665,0.5688888888888889,0.4786286704993665,0.2369268850561891];
  let vac=0, minvac=1;
  for(let j=-n;j<2*n;j++){ // interval s in [j/n,(j+1)/n], subdivide 8x
    const SUB=8; for(let t=0;t<SUB;t++){ const lo=(j+t/SUB), hi=(j+(t+1)/SUB);
      for(let g=0;g<5;g++){ const z=(lo+hi)/2+gx[g]*(hi-lo)/2; let v=0; for(let k=Math.floor(z)-2;k<=Math.floor(z)+2;k++){ const hk=(k>=-n&&k<2*n)?Math.max(h[k+n],0):1; v+=hk*K(z-k);} minvac=Math.min(minvac,v); vac+=gw[g]*(hi-lo)/2*phi(v)/n; } } }
  const PhiGn=-Dn-1-vac;
  const logPn=(Math.log(a)-lgammaFact(n))/n;
  console.log(`n=${n} a(n)=${a}  sum h=${sumh.toFixed(9)} (2n=${2*n})  LHS=${LHS.toFixed(6)} RHS_exact=${RHS.toFixed(6)} slack=${(RHS-LHS).toFixed(6)} ${RHS>=LHS-1e-9?'OK':'VIOLATED'}`);
  console.log(`      (1/n)logP_n=${logPn.toFixed(6)}  -D_n-1-(1/n)sum phi(h)=${(-Dn-1-sumphi/n).toFixed(6)}  Phi(g_n)=${PhiGn.toFixed(6)}  D_n=${Dn.toFixed(6)} min(1-Tg_n)=${minvac.toFixed(6)}  Jensen 2.3: int phi(1-Tg_n)=${vac.toFixed(6)} <= (1/n)sum phi(h)=${(sumphi/n).toFixed(6)} ${vac<=sumphi/n+1e-9?'OK':'VIOLATED'}`);
}
