// occupancy probability of each difference k=p(i)-i in a uniformly random valid permutation (all p(i)-i distinct)
const n=+process.argv[2];
const usedCol=new Uint8Array(n), usedS=new Uint8Array(2*n+1);
const occ=new Float64Array(2*n+1); let total=0;
const stack=new Int32Array(n);
(function rec(i){
  if(i===n){ total++; for(let a=0;a<n;a++) occ[stack[a]]++; return; }
  for(let j=0;j<n;j++){ if(usedCol[j]) continue; const s=j-i+n; if(usedS[s]) continue;
    usedCol[j]=1; usedS[s]=1; stack[i]=s; rec(i+1); usedCol[j]=0; usedS[s]=0; }
})(0);
const out=[]; for(let k=0;k<n;k++) out.push((occ[k+n]/total).toFixed(4));
console.log('n='+n+' a(n)='+total+'  P(difference k is used), k=0..n-1: '+out.join(' '));
