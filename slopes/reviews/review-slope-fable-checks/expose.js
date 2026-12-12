// Referee test of the finite-n inequalities behind the upper bound of 13.1.
// For score u*p(i) - v*i, enumerate all valid permutations, get p_ij, h_k and test
// (E1) log a(n) + log(((r-1)n)!) <= sum_i H(p_i.) + a log a - sum_k phi(h_k)
//                                     + sum_i J2(m_i) + a*J1(max_k h_k/a)           [exact, every n]
// (E2) U_n := -D_n - 1 - (1/n) sum_k phi(h_k)  <=  Phi(g_n)  <=  V_{u,v}            [exact, every n]
// and also computes Phi(g_n) itself by numerical integration of the interpolated score density.
const [u,v,nmax]=process.argv.slice(2).map(Number);
const r=u+v;
const phi=w=>w<=0?0:w*Math.log(w);
const J1=m=>(1+m)*Math.log(1+m)-(m>0?m*Math.log(m):0)-1;
const J2=m=>Math.log(1+m)-2+(m>0?2*Math.sqrt(m)*Math.atan(1/Math.sqrt(m)):0);
function lgamma1(n){let s=0;for(let i=2;i<=n;i++)s+=Math.log(i);return s;}
// density of u*U - v*W, U,W uniform on [0,1]
function K(z){ // (1/(u v)) * length of {t in [0,u]: t - z in [0,v]}  where t=uU, w=vW=t-z
  const lo=Math.max(0,z), hi=Math.min(u,z+v); return hi>lo?(hi-lo)/(u*v):0; }
for(let n=2;n<=nmax;n++){
  const cnt=Array.from({length:n},()=>new Float64Array(n));
  const usedCol=new Uint8Array(n), usedS=new Uint8Array(r*n+1), perm=new Int32Array(n);
  let total=0;
  (function rec(i){
    if(i===n){ total++; for(let a=0;a<n;a++) cnt[a][perm[a]]++; return; }
    for(let j=0;j<n;j++){ if(usedCol[j]) continue; const s=u*j-v*i+v*n; if(usedS[s]) continue;
      usedCol[j]=1; usedS[s]=1; perm[i]=j; rec(i+1); usedCol[j]=0; usedS[s]=0; }
  })(0);
  const a=(r-1)*n;
  const h=new Float64Array(r*n).fill(1);
  let Hsum=0, Dn=0, J2sum=0;
  for(let i=0;i<n;i++){ let m=0; for(let j=0;j<n;j++){ const p=cnt[i][j]/total; if(p>0){ Hsum-=p*Math.log(p); Dn+=p*Math.log(n*p)/n; h[u*j-v*i+v*n]-=p; if(p>m)m=p; } } J2sum+=J2(m); }
  let phisum=0, hmax=0, hmin=1; for(let k=0;k<r*n;k++){ const hk=Math.max(h[k],0); phisum+=phi(hk); if(hk>hmax)hmax=hk; if(hk<hmin)hmin=hk; }
  const lhs=Math.log(total)+lgamma1(a);
  const rhs=Hsum + a*Math.log(a) - phisum + J2sum + a*J1(hmax/a);
  const Un=-Dn-1-phisum/n;
  // Phi(g_n): score density Tg_n(s)= sum_k (1-h_k) K(n s - k)  (k is true label = index - v n); integrate phi(1-Tg_n) numerically
  let integ=0, tmax=0; const M=200; // Simpson-free: midpoint with M points per unit label interval (integrand piecewise smooth)
  for(let c=-v*n; c<u*n; c++){ for(let q=0;q<M;q++){ const z=c+(q+0.5)/M; let T=0;
      for(let k=Math.floor(z)-u-1;k<=Math.floor(z)+v+1;k++){ const idx=k+v*n; if(idx<0||idx>=r*n) continue; T+=(1-h[idx])*K(z-k); }
      if(T>tmax)tmax=T; integ+=phi(Math.max(1-T,0))/(M*n); } }
  const PhiGn=-Dn-1-integ;
  console.log(`(${u},${v}) n=${String(n).padStart(2)} a(n)=${String(total).padStart(9)}  (1/n)logP_n=${((Math.log(total)-lgamma1(n))/n).toFixed(5)}  E1: lhs=${lhs.toFixed(4)} <= rhs=${rhs.toFixed(4)} ${lhs<=rhs+1e-9?'OK':'**FAIL**'}  U_n=${Un.toFixed(6)}  Phi(g_n)=${PhiGn.toFixed(6)} (max Tg_n=${tmax.toFixed(4)}, min h=${hmin.toFixed(4)})  ${Un<=PhiGn+1e-6?'OK':'**FAIL U_n>Phi(g_n)**'}`);
}
