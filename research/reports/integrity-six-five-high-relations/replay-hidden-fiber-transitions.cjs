'use strict';
const assert=require('node:assert/strict');
const F=[0,1];for(let k=2;k<25;k++)F.push(F.at(-1)+F.at(-2));
let links=0,smallestNum=1,smallestDen=1,maxProjectedDegree=0,fibers=0,orders=0,freeComp=0,reverseComp=0,endpointChecks=0;
for(let n=2;n<=8;n++){
 const long=[];for(let i=0;i<n;i++)for(let j=i+2;j<n;j++)long.push([i,j]);
 const edgeCounts=new Map(),map=new Map(),diag=Array.from({length:n-2},(_,i)=>long.findIndex(([a,b])=>a===i&&b===i+2));
 function rec(seq,used){
  if(seq.length===n){
   const r=Array(n);seq.forEach((x,i)=>r[x]=i);
   let h=0,b=0;long.forEach(([x,y],i)=>{if(r[x]>r[y])h|=1<<i;});
   for(let i=0;i<n-1;i++)if(r[i]>r[i+1])b|=1<<i;
   if(!map.has(h))map.set(h,[]);map.get(h).push(b);orders++;
   for(let a=0;a+1<n;a++){
    const u=Math.min(seq[a],seq[a+1]),v=Math.max(seq[a],seq[a+1]);
    if(v-u<2)continue;
    const k=h+":"+long.findIndex(([x,y])=>x===u&&y===v);
    edgeCounts.set(k,(edgeCounts.get(k)||0)+1);
   }return;
  }
  for(let i=0;i<n;i++)if(!(used>>i&1))rec(seq.concat(i),used|1<<i);
 }rec([],0);
 for(const [h,seq] of map){
  fibers++;
  const union=seq.reduce((a,b)=>a|b,0),common=seq.reduce((a,b)=>a&b,(1<<(n-1))-1),free=union^common;
  let target=1;
  for(let i=0;i<n-1;){
   if(!(free>>i&1)){i++;continue;}
   let k=i+1;while(k<n-1&&(free>>k&1))k++;
   const r=k-i;target*=F[r+2];freeComp++;
   const phase=r>=2?(h>>diag[i]&1):0;
   if(phase)reverseComp++;
   for(let p=i+1;p<k-1;p++)assert((h>>diag[p]&1)===phase);
   for(const p of new Set([i,k-1])){
    const s=seq.filter(b=>(b>>p&1)!==phase).length;
    assert(s*F[r+2]===seq.length*F[r]);endpointChecks++;
   }
   i=k;
  }
  assert(target===seq.length);
  let degree=0;
  for(let b=0;b<long.length;b++){
   const adj=map.get(h^(1<<b));if(!adj)continue;
   degree++;links++;
   const pool=new Set(adj),share=seq.filter(mask=>pool.has(mask)).length;
   assert(share===(edgeCounts.get(h+":"+b)||0));
   assert(share>0&&share*25>=seq.length&&share*25>=adj.length);
   if(share*smallestDen<smallestNum*seq.length){smallestNum=share;smallestDen=seq.length;}
  }
  assert(degree<=25*(n-1));maxProjectedDegree=Math.max(degree,maxProjectedDegree);
 }
}
console.log({fibers,orders,freeComp,reverseComp,endpointChecks,links,maxProjectedDegree,smallestNum,smallestDen});