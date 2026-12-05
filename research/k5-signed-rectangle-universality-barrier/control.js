"use strict";
const A=require("node:assert/strict");
const V=n=>Array.from({length:n},(_,i)=>i);
const bin=(a,b)=>{a=BigInt(a);b=BigInt(b);if(b>a)return 0n;let z=1n;for(let j=1n;j<=b;j++)z=z*(a-j+1n)/j;return z;};
let tiers=0, L=0, validation=0, half=0, fieldRuns=0, identities=0;
for(const n of [16,17,24,32,64,80,96,128]){
 const N=n*n,b=Math.ceil(Math.log2(2*n)),v=Math.floor(N/(64*b)),q=Math.floor(N/64);
 let c=0n;
 for(let i=0;i<=q;i++)c+=bin(N,i)*2n**BigInt(i);
 const bsk=v===0?1n: BigInt(v+1)*BigInt(2*n*v)**BigInt(v);
 const d=bin(2*N+v,v);
 A(bsk*d*c <= 2n**BigInt(Math.floor(N/2))); tiers++;
}
const skeletons=[
 [[[0,1],[0,1]],[[1,2],[1,2]]],
 [[[0,2],[0,2]],[[0,1,2],[1]]],
 [[[0,1,2],[0,1,2]],[[0],[0]]]
];
for(const p of [2,3])for(const blocks of skeletons)for(const edit of [[],[1],[0,4]]){
 const ed=new Set(edit), ix=V(9).filter(i=>!ed.has(i));
 const v=blocks.reduce((a,[l,r])=>a+l.length+r.length,0);
 const variants=new Map(), boolVariants=new Map(), prod=V(v);
 for(let x=0;x<p**v;x++){
  let y=x;for(let i=0;i<v;i++){prod[i]=y%p;y=(y-prod[i])/p;}
  const a=V(9).map(()=>0);
  let cursor=0;
  for(const [l,r] of blocks){
   for(let i=0;i<l.length;i++)for(let j=0;j<r.length;j++)
      a[3*l[i]+r[j]]=(a[3*l[i]+r[j]]+prod[cursor+i]*prod[cursor+l.length+j])%p;
   cursor+=l.length+r.length;
  }
  const support=ix.reduce((m,i)=>m|((a[i]!==0)?1<<i:0),0);
  variants.set(support,a.slice());
  if(ix.every(i=>a[i]===0||a[i]===1))boolVariants.set(support,a.slice());
 }
 const sorted=[...variants.keys()].sort((a,b)=>a.toString(2).replaceAll("0","").length-b.toString(2).replaceAll("0","").length);
 A(BigInt(sorted.length)<=bin(2*ix.length+v,v));
 for(let i=0;i<sorted.length;i++)for(let j=0;j<=i;j++){
  const a=variants.get(sorted[j]);let value=1;
  for(const c of ix)if((sorted[i]>>c)&1)value=(value*a[c])%p;
  A.equal(value===0,i!==j);validation++;
 }
 for(const [i] of boolVariants)for(const [j,a] of boolVariants){
  let value=1;for(const c of ix)value=value*(((i>>c)&1)?a[c]:1-a[c])%p;
  A.equal(value,+(i===j));identities++;
 }
 fieldRuns++;L+=sorted.length;
}
for(const n of [2,4,8,16,32,64]){
 const had=(i,j)=>((i&j).toString(2).replaceAll("0","").length%2)?-1:1;
 let overall=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  let sum=0;for(let k=0;k<n;k++)sum+=had(i,k)*had(j,k);
  A.equal(sum,i===j?n:0);
  overall+=had(i,j);
 }
 A.equal(overall,n);
 const sample=V(n*n).filter(i=>i%7===0), k=sample.length, bad=new Set(sample),r=[0,0,0,0];
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  const h=had(i,j),b=bad.has(i*n+j);
  r[0]+=h===1?1:0;r[1]+=h===1&&!b?1:0;r[2]+=b?h*h:0;r[3]+=!b?h*h:0;
 }
 A.equal(r[0],(n*n+n)/2);A(r[1]>=r[0]-k);A.equal(r[2],k);A.equal(r[2]+r[3],n*n);
 half++;
}
A(tiers&&L&&validation&&half&&fieldRuns&&identities);
console.log(JSON.stringify({tiers,distinctSupportPatterns:L,triangularChecks:validation,fieldRuns,booleanIndicatorChecks:identities,hadamardFixtures:half}));
