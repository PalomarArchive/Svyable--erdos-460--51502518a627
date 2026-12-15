const assert=(x,m)=>{if(!x)throw Error(m);};let checked=0;
for(const ps of [[2],[2,3],[2,3,5],[2,3,5,7],[2,3,5,7,11]]){
 const period=ps.reduce((a,b)=>a*b,1), den=ps.reduce((a,p)=>a*BigInt((p-1)**2),1n);
 let sum=0n,w=0n;
 for(let h=1;h<=2*period;h++){
  const num=ps.reduce((a,p)=>a*BigInt((p-1)**2-1+(h%p===0?p:0)),1n);
  sum+=num-den;
  w+=(num-den)*BigInt(2*period+1-h);
  assert(sum<=0n&&w<=0n,"positive prefix");
  if(h%period===0)assert(sum===0n,"nonzero complete-cycle mean");
  checked++;
 }
}
console.log(JSON.stringify({exactPrefixes:checked}));