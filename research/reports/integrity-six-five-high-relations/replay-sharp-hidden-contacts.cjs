'use strict';
const assert=require('node:assert/strict');
const F=[0,1];for(let k=2;k<13;k++)F.push(F.at(-1)+F.at(-2));
let blockLayouts=0,withinLayouts=0,explicitMin=false,explicitMax=false,links=0,smallestNum=1,smallestDen=1,maxProjectedDegree=0,fibers=0,orders=0,freeComp=0,reverseComp=0,endpointChecks=0;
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
  let target=1,base=common,components=[];
  for(let i=0;i<n-1;){
   if(!(free>>i&1)){i++;continue;}
   let k=i+1;while(k<n-1&&(free>>k&1))k++;
   const r=k-i;target*=F[r+2];freeComp++;
   const phase=r>=2?(h>>diag[i]&1):0;
   if(phase)reverseComp++;
   components.push([i,k,phase]);
   if(phase)for(let p=i;p<k;p++)base|=1<<p;
   for(let p=i+1;p<k-1;p++)assert((h>>diag[p]&1)===phase);
   for(const p of new Set([i,k-1])){
    const s=seq.filter(b=>(b>>p&1)!==phase).length;
    assert(s*F[r+2]===seq.length*F[r]);endpointChecks++;
   }
   i=k;
  }
  assert(target===seq.length);
  const isRev=(a,b,mask)=>b-a===1?Boolean(mask>>a&1):Boolean(h>>long.findIndex(([u,v])=>u===a&&v===b)&1);
  const order=mask=>Array.from({length:n},(_,i)=>i).sort((u,v)=>u<v?(isRev(u,v,mask)?1:-1):(isRev(v,u,mask)?-1:1));
  const O=order(base),pos=Array(n);O.forEach((v,p)=>pos[v]=p);
  for(const [a,b,phase] of components)for(let j=a;j<b;j++)assert(pos[j+1]-pos[j]===(phase?-1:1));
  for(const p of seq){
   const approx=O.slice();
   for(let i=0;i<n-1;i++)if((p^base)>>i&1){const w=pos[i],z=pos[i+1];[approx[w],approx[z]]=[approx[z],approx[w]];}
   assert(((actual)=>approx.every((v,i)=>v===actual[i]))(order(p)));withinLayouts++;
  }
  blockLayouts++;

  let degree=0;
  for(let b=0;b<long.length;b++){
   const adj=map.get(h^(1<<b));if(!adj)continue;
   degree++;links++;
   const pool=new Set(adj),share=seq.filter(mask=>pool.has(mask)).length;
   assert(share===(edgeCounts.get(h+":"+b)||0));
   assert(share>0&&share*13>=seq.length&&share*13>=adj.length);
   if(n===6&&h===0&&long[b][0]===1&&long[b][1]===4&&share===1&&seq.length===13)explicitMin=true;
   if(share*smallestDen<smallestNum*seq.length){smallestNum=share;smallestDen=seq.length;}
  }
  assert(n<3||degree<=2*n-4);if(n===8&&degree===12)explicitMax=true;maxProjectedDegree=Math.max(degree,maxProjectedDegree);
 }
}
assert(explicitMin&&explicitMax);
console.log({blockLayouts,withinLayouts,fibers,orders,freeComp,reverseComp,endpointChecks,links,maxProjectedDegree,smallestNum,smallestDen});
