'use strict';
const assert = require('node:assert/strict');
const bit=i=>1<<i;
function literal(n) {
 const adj=Array.from({length:n},()=>[]);
 for(let i=0;i<n;i++)for(let k=1;k<=2;k++){
  const j=(i+k)%n;adj[i].push([j,k,i]);adj[j].push([i,k,i]);
 }
 const all=new Set(),F=(1<<n)-1;
 function visit(i,S,u,R,B){
  if(S===F){if(u>i)return;for(const [j,k,l] of adj[i])if(j===0){
   const r=R|(k===1?bit(l):0),b=B|(k===2?bit(l):0);
   all.add(r+":"+b);
  }return;}
  for(const [j,k,l] of adj[i])if(!(S&bit(j)))visit(j,S|bit(j),u||j,R|(k===1?bit(l):0),B|(k===2?bit(l):0));
 }
 visit(0,1,0,0,0);
 return all;
}
function byGap(n) {
 const F=(1<<n)-1,A=new Set;
 for(let I=0;I<=F;I++){
   let valid=true,R=F,B=0;
   for(let i=0;i<n;i++)if(I&bit(i)){
    if(I&(bit((i+1)%n)|bit((i+2)%n))){valid=false;break;}
    R &= ~(bit((i+n-1)%n)|bit((i+1)%n));
    B |= bit(i)|bit((i+n-1)%n);
   }
   if(valid)A.add(R+":"+B);
 }
 for(let j=0;j<n;j++){
   const R=bit((j+n-1)%n)|bit((j+1)%n),B=F&~(bit((j+n-1)%n)|bit(j));
   A.add(R+":"+B);
 }
 if(n%2)A.add("0:"+F);
 return A;
}
const a=[1n,2n,3n],hc=[];
for(let j=3;j<=256;j++)a[j]=a[j-1]+a[j-3];
let exact=0,marks=0;
for(let n=5;n<=256;n++){
 const R=a[n-2]+2n, B=2n*a[n-5]+BigInt(n-2+n%2);hc[n]=R+B;
 if(n>=11)assert.equal(hc[n],2n*hc[n-1]-hc[n-3]-hc[n-5]+hc[n-6]);
 assert.equal(Number(R%2n),+([0,1,2,4].includes(n%7)));assert.equal(B%2n,0n);
 if(n>18)continue;
 const x=literal(n), y=byGap(n);
 assert.equal(x.size,y.size);for(const z of x)assert(y.has(z));exact+=x.size;
 assert.equal(BigInt(x.size),R+B);
 const a0=[...x].map(z=>z.split(":").map(Number));
 for(let i=0;i<n;i++)for(let j=0;j<2;j++){
   assert.equal(BigInt(a0.filter(row=>row[j]&bit(i)).length),j===0?R:B);marks++;
 }
}
console.log({exactCycleEdgeSets:exact,literalMarkedChecks:marks,paperRecurrenceChecks:246});
