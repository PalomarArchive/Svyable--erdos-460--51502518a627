// Exact replay of the interval-translation input, not an analytic sieve verifier.
const primes=[2,3,5,7], ranges=[1,3,8,29,64], starts=[0,1,53,111,314,7777,100001];
const rem=(x,p)=>((x%p)+p)%p;
let checked=0,incompatible=0,different=0;
for(let flags=1;flags<16;flags++){
 const ps=primes.filter((p,i)=>flags>>i&1),q=ps.reduce((x,p)=>x*p,1);
 for(const a of [2,3,8,11])for(const b of [12,15,19,22])for(const cut of [2,3,5,7]){
  const residues=ps.map(p=>new Set([rem(b,p),...(p<=cut?[rem(a,p)]:[])]));
  const countResidues=residues.reduce((x,s)=>x*s.size,1);
  const complements=residues.reduce((x,s,i)=>x*(ps[i]-s.size),1);
  for(const start of starts)for(const H of ranges){
   let c=0,d=0;for(let n=start+1;n<=start+H;n++){
    const hits=ps.map((p,i)=>residues[i].has(rem(n,p)));
    c+=+hits.every(Boolean);d+=+hits.every(z=>!z);
   }
   if(Math.abs(q*c-H*countResidues)>q*countResidues)throw Error("remainder bound");
   if(Math.abs(q*d-H*complements)>q*complements)throw Error("complement remainder bound");
   if(complements===0){if(d!==0)throw Error("incompatible residue not empty");incompatible++;}
   if(c*q!==H*countResidues)different++;
   checked++;
  }
 }
}
if(checked!==33600||incompatible===0||different===0)throw Error("coverage guard");
console.log(JSON.stringify({checked,incompatible,nonzeroRemainders:different}));