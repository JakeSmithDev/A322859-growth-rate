// Sanity check of claimed rho = exp(V_{1,1}) against published A099152 terms
const fs=require('fs');
const a=fs.readFileSync(process.argv[2],'utf8').trim().split(',').map(s=>BigInt(s.trim()));
const rho=0.655453185868347409, V=Math.log(rho);
let f=1n; const P=[];
for(let n=0;n<a.length;n++){ if(n>0) f*=BigInt(n); P.push(Number(a[n])/Number(f)); }
console.log('n  P_n            (1/n)logP_n   sqrt(P_n/P_{n-2})  P_n/P_{n-1}   P_n*exp(-nV)');
for(let n=2;n<a.length;n++){
  console.log(String(n).padStart(2), P[n].toExponential(8), (Math.log(P[n])/n).toFixed(6), Math.sqrt(P[n]/P[n-2]).toFixed(7), (P[n]/P[n-1]).toFixed(7), (P[n]*Math.exp(-n*V)).toFixed(7));
}
// Richardson-type extrapolation of two-step ratio r_n = sqrt(P_n/P_{n-2}) assuming r_n = rho*(1 + c/n^2) or rho*(1+c/n)
console.log('\nextrapolations of two-step ratio (same parity):');
const r=n=>Math.sqrt(P[n]/P[n-2]);
for(let n=12;n<a.length;n++){
  // model 1/n: r_n = L + c/n using n and n-2
  const L1=(n*r(n)-(n-2)*r(n-2))/2;
  // model 1/n^2
  const L2=(n*n*r(n)-(n-2)*(n-2)*r(n-2))/(n*n-(n-2)*(n-2));
  console.log(n, 'r_n',r(n).toFixed(8),' 1/n-model',L1.toFixed(8),' 1/n^2-model',L2.toFixed(8));
}
// C_n = P_n exp(-nV): look at successive differences
console.log('\nC_n=P_n e^{-nV} and fits:');
const C=n=>P[n]*Math.exp(-n*V);
for(let n=10;n<a.length;n++){
  console.log(n, C(n).toFixed(8), 'C_n-C_{n-2}', (C(n)-C(n-2)).toExponential(3), 'n^2*(diff)', (n*n*(C(n)-C(n-2))).toFixed(4));
}
// fit log P_n = c0 + V' n + alpha log n over last few same-parity points (3 unknowns, 3 points)
function fit(n1,n2,n3){
  const y=[n1,n2,n3].map(n=>Math.log(P[n]));
  // solve
  const M=[[1,n1,Math.log(n1)],[1,n2,Math.log(n2)],[1,n3,Math.log(n3)]];
  const det=m=>m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]);
  const D=det(M); const sol=[0,1,2].map(c=>{const m=M.map((row,i)=>row.map((v,j)=>j===c?y[i]:v)); return det(m)/D;});
  return sol;
}
console.log('\n3-point fits logP = c0 + V n + alpha log n:');
for(const t of [[18,20,22],[17,19,21],[16,19,22],[14,18,22],[20,21,22],[12,17,22]]){const s=fit(...t); console.log(t.join(','),'V=',s[1].toFixed(6),'exp(V)=',Math.exp(s[1]).toFixed(6),'alpha=',s[2].toFixed(4),'C=',Math.exp(s[0]).toFixed(4));}
