// Exact integer classification control, no analytic rate claimed.
const C=600,B=9,M=B*C+20;const lp=new Int32Array(M+1);let ps=[];for(let i=2;i<=M;i++)if(!lp[i]){ps.push(i);for(let x=i;x<=M;x+=i)if(!lp[x])lp[x]=i}
const ex=[2,3,5,7];const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a), mod=(a,p)=>(a%p+p)%p;
let checks=0, modes=[0,0,0], survivors=[0,0,0], coefficients=0;
for(let a=-9;a<=9;a++) for(let b=1;b<=B;b++) if(gcd(a,b)===1) for(let seed=0;seed<30;seed++){
 const residue=p=>mod(seed*13+p*19+a*37+b*53,p);
 const isBase=(p,d)=>mod(b*d-a,p)===0;
 const isExceptional=p=>ex.includes(p)||b%p===0;
 const E=ex.filter(p=>b%p!==0&&!isBase(p,residue(p)));
 const cut=Math.max(32,Math.abs(a)+b+3);
 const Eall=[...new Set([...ex,...ps.filter(p=>p<=b&&b%p===0)])];
 let c=0;
 const smooth=t=>{for(let p of E)while(t%p===0)t/=p;return t===1};
 for(let t=1;t<=b;t++)if((t<b||a<0)&&smooth(t))c+= E.filter(p=>t%p!==0).reduce((u,p)=>u*(p-2)/(p-1),1/t);
 if((c>0)!==(b>=2||a<0&&!E.includes(2)))throw Error("coefficient");
 coefficients++;
 for(let d=cut;d<=C;d++){
  const permitted=Eall.every(p=>mod(d,p)!==residue(p));
  const val=b*d-a;
  let rough=true;
  for(let p of ps){if(p>d)break;if(isExceptional(p)?mod(d,p)===residue(p):isBase(p,d)){rough=false;break;}}
  let v=val,t=1;
  while(v>1&&E.includes(lp[v])){t*=lp[v];v/=lp[v];}
  for(let p of E)while(v%p===0){t*=p;v/=p;}
  const predicted=permitted&&(v===1||(lp[v]===v&&v>d&&(t<b||t===b&&a<0)));
  if(predicted!==rough)throw Error(JSON.stringify({a,b,d,seed,E,predicted,rough,t,v}));
  const k=b>=2?0:a<0?1:2;modes[k]++;if(rough)survivors[k]++;
  checks++;
 }
}
console.log({checks,modes,survivors,coefficients})