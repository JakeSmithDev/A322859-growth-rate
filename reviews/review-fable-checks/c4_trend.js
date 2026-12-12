// Check 4 (referee): is the known data compatible with rho = e^V = 0.78469005...?
// a(0..12) recomputed by my own brute force (c1_entropy.js); a(13..20) as listed in the folder's
// older checks.js; a(22) from the brief. Not a proof of anything: only a compatibility test.
const A=[1n,1n,2n,4n,14n,52n,256n,1396n,9064n,62420n,500000n,4250180n,40738880n,410140060n,4572668112n,53214384548n,676739353112n,8936781587252n,127651008968880n,1885965043925824n,29896026106422368n];
const V=-0.242466474121627, rho=Math.exp(V);
const lf=n=>{let s=0;for(let i=2;i<=n;i++)s+=Math.log(i);return s;};
const logP=n=>Math.log(Number(A[n]))-lf(n);
console.log('n   (1/n)logP_n   ratio a(n)/(n a(n-1))   logP_n - V n   second difference of logP_n');
for(let n=2;n<=20;n++){ const r=Number(A[n])/(n*Number(A[n-1])); const sd=n>=3?(logP(n)-2*logP(n-1)+logP(n-2)):NaN;
  console.log(`${String(n).padStart(2)}  ${(logP(n)/n).toFixed(6)}   ${r.toFixed(6)}   ${(logP(n)-V*n).toFixed(5)}   ${isNaN(sd)?'':sd.toFixed(5)}`); }
const a22=8510681144596334784n; const lp22=Math.log(Number(a22))-lf(22);
console.log(`22  ${(lp22/22).toFixed(6)}   -          ${(lp22-V*22).toFixed(5)}`);
// two-point slope estimates of the rate using same-parity pairs (removes the visible even/odd oscillation)
for(const [n1,n2] of [[10,20],[12,20],[14,20],[16,20],[18,20],[11,19],[13,19],[15,19],[17,19],[20,22]]){
  const l2=n2===22?lp22:logP(n2); console.log(`slope (logP_${n2}-logP_${n1})/${n2-n1} = ${((l2-logP(n1))/(n2-n1)).toFixed(6)}   (V = ${V.toFixed(6)})`); }
// necessary condition from Section 2: P_n <= exp(nV + o(n)); and from uniform target: P_n >= exp(-n/4 - o(n)).
