"use strict";
const main=()=>{
function C(n,d){if(n<0)return (d%2?-1:1)*C(d-n-1,d);let z=1;if(d<0||d>n)return 0;for(let j=1;j<=d;j++)z=z*(n-j+1)/j;return z;}
const pc=x=>{let s=0;for(;x;x&=x-1)s++;return s;};
let cases=[],pairs=0,zeroChecks=0,decoded=0;
let seed=5431115;const rng=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed&1;};
const parity=x=>{let p=0;for(;x;x&=x-1n)p^=1;return p;};
for(let k=1;k<=6;k++){
 let u=2*k,S=Array.from({length:1<<u},(_,i)=>i).filter(i=>pc(i)===k),L=S.length,bb=S.map((_,j)=>1n<<BigInt(j));
 for(let m=1;m<=k;m++){
  let d=k-m;let fit=S.map((s,i)=>S.reduce((z,t,j)=>{let v=C(pc(s&t)-m,d)&1;pairs++;
   if(i===j&&v!==1)throw Error("diagonal");
   if(i!==j&&pc(s&t)>=m){zeroChecks++;if(v)throw Error("forbidden support");}
   return v?z|bb[j]:z;},0n));
  let basis=Array(L).fill(0n),rank=0;
  for(let v of fit)while(v){let j=v.toString(2).length-1;if(!basis[j]){basis[j]=v;rank++;break;}v^=basis[j];}
  if(rank>C(u,d))throw Error("rank");
  for(let trial=0;trial<3;trial++){
   let input=bb.reduce((v,b)=>rng()?v|b:v,0n),hint=basis.map(v=>parity(v&input));
   for(let i=0;i<L;i++){
    let v=fit[i],y=0;while(v){let j=v.toString(2).length-1;if(!basis[j])throw Error("row span");v^=basis[j];y^=hint[j];}
    if((y^parity((fit[i]^bb[i])&input))!==+!!(input&bb[i]))throw Error("decode");decoded++;
   }
  }
  cases.push({u,m,d,L,rank,cap:C(u,d)});
 }
}
return {cases:cases.length,pairs,zeroChecks,decoded,details:cases};};
console.log(JSON.stringify(main()));
