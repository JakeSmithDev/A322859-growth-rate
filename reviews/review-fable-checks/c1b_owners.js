// Check 1b (referee): the combinatorial fact behind the (1-t)^2 availability probability of Section 2.2.
// For every valid p, every real row i and every other column j != p(i): the owner of column j and the
// owner of score 2j-i (a real row, or else an auxiliary row) exist, differ from row i, and differ from
// each other. Then a Monte Carlo test of the availability probability itself for n=4.
let total=0, bad=0;
for(let n=2;n<=9;n++){ const p=new Int32Array(n).fill(-1), usedV=new Uint8Array(n), usedS=new Int32Array(3*n).fill(-1); let cnt=0;
  (function rec(i){ if(i===n){ cnt++; const inv=new Int32Array(n); for(let a=0;a<n;a++) inv[p[a]]=a;
      for(let a=0;a<n;a++) for(let j=0;j<n;j++){ if(j===p[a]) continue; total++; const colOwner=inv[j], scoreOwner=usedS[2*j-a+n]; // -1 => auxiliary row
        if(colOwner===a||scoreOwner===a||scoreOwner===colOwner) bad++; } return; }
    for(let v=0;v<n;v++){ if(usedV[v]) continue; const s=2*v-i+n; if(usedS[s]>=0) continue; usedV[v]=1; usedS[s]=i; p[i]=v; rec(i+1); usedV[v]=0; usedS[s]=-1; } })(0);
  console.log(`n=${n}: ${cnt} valid permutations`); }
console.log(`(row, alternative column) pairs checked: ${total}; violations of "two distinct other owners": ${bad}`);
// Monte Carlo: n=4, p = [1,3,0,2] (scores 2,5,-2,1 distinct), auxiliary rows own the vacant labels in increasing order.
{ const n=4, p=[1,3,0,2], S=[]; for(let k=-n;k<2*n;k++) S.push(k); const used=new Map(); p.forEach((v,i)=>used.set(2*v-i,i)); const vac=S.filter(k=>!used.has(k));
  const owner=new Map(); p.forEach((v,i)=>owner.set(2*v-i,i)); vac.forEach((k,a)=>owner.set(k,n+a)); // rows 0..n-1 real, n..3n-1 auxiliary
  const colOwner=j=>p.indexOf(j); let st=12345; const rnd=()=>{ st^=st<<13; st>>>=0; st^=st>>>17; st^=st<<5; st>>>=0; return st/4294967296; };
  const T=400000; for(const t of [0.2,0.5,0.8]){ let availReal=0, availAux=0; const i=1, j=0 /* alternative column for real row 1 */, a=n+2, k=owner.has(5)?5:vac[0]; // alternative label 5 for auxiliary row n+2
    for(let it=0;it<T;it++){ const clk=Array.from({length:3*n},rnd); if(clk[colOwner(j)]>t&&clk[owner.get(2*j-i)]>t) availReal++; if(clk[owner.get(k)]>t) availAux++; }
    console.log(`t=${t}: P(alternative cell of a real row available) = ${(availReal/T).toFixed(4)} vs (1-t)^2 = ${((1-t)**2).toFixed(4)};  P(alternative label of an auxiliary row available) = ${(availAux/T).toFixed(4)} vs 1-t = ${(1-t).toFixed(4)}`); } }
