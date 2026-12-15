// Exact finite regression for the two CRT constructions (not the mean asymptotic).
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
const isPrime=n=>n>=2&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,i)=>i+2).every(d=>n%d);
function greedy(n,D,z){
 const A=z?[n]:[],offset=[];
 for(let d=1;d<=D&&BigInt(d)<n;d++){
  const m=n-BigInt(d);
  if(A.every(a=>gcd(a,m)===1n)){A.push(m);offset.push(d);}
 }
 return offset;
}
let reserved=0,forced=0,cases=0;
for(let y=3;y<=25;y++){
 const ps=Array.from({length:y-1},(_,i)=>i+2).filter(isPrime),P=ps.reduce((a,p)=>a*BigInt(p),1n);
 const F=Array.from({length:y+1},(_,i)=>i+2).filter(isPrime).reduce((a,p)=>a*BigInt(p),1n);
 for(const mul of [1n,3n,13n])for(const z of [false,true]){
   const A=greedy(P*mul+1n,y*y,z);
   if(A[0]!==1)throw Error("first offset not selected");
   for(const d of A.slice(1)){if(gcd(BigInt(d-1),P)!==1n)throw Error("reservation failed");reserved++;}
   const s=z?2:0,n=F*mul+BigInt(s),B=new Set(greedy(n,y+2,z));
   for(const p of ps)if(p>2){
    if(!B.has(p+s)||(n-BigInt(p+s))%BigInt(p)!==0n)throw Error("proper prime forcing failed");
    forced++;
   }
   cases++;
 }
}
if(cases!==138||reserved===0||forced===0)throw Error("empty or incomplete regression");
console.log(JSON.stringify({cases,reserved,forced}));