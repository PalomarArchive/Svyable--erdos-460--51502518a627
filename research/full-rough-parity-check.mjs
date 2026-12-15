// Exact CRT and alternating-series regression checks for the fixed-residue result.
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
const primes=Array.from({length:127},(_,i)=>i+2).filter(x=>{for(let k=2;k*k<=x;k++)if(x%k===0)return false;return true;});
const den=primes.reduce((a,p)=>a*BigInt(p),1n);
const lcm=Array.from({length:128},(_,i)=>BigInt(i+1)).reduce((a,b)=>a/gcd(a,b)*b);
const D=den*lcm;
let partial=0n,previous=0n,lower=0n,upper=0n;
for(let d=2;d<=128;d++){
 let num=den;for(const p of primes)if(p<=d)num=num/BigInt(p)*BigInt(p-1);
 const term=2n*num*(lcm/BigInt(d));
 if(d>2&&term>=previous)throw Error("expected strictly decreasing terms");
 previous=term;partial+=d%2?-term:term;
 if(d%2===0)upper=partial;else lower=partial;
 if(d>2&&(9n*lower<0n||lower*18n<5n*D||upper<lower))throw Error("bad alternating bracket");
}
for(const Q of [2n,3n,4n,6n,15n,30n,105n]){
 const phi=Array.from({length:Number(Q)},(_,i)=>BigInt(i)).filter(x=>gcd(x,Q)===1n).length;
 for(let a=0n;a<Q;a++){
  let total=0;for(let d=0n;d<Q;d++)if(gcd((a-d+Q)%Q,Q)===1n)total++;
  if(total!==phi)throw Error("incorrect periodic mean");
 }
}
console.log(JSON.stringify({terms:127,contrastLower:Number(lower*1000000n/D)/1000000,contrastUpper:Number((upper*1000000n+D-1n)/D)/1000000,moduli:7}));
