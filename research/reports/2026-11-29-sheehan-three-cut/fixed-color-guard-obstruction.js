"use strict";
const assert=(b,s)=>{if(!b)throw Error(s);};
const T=[[0,16,8],[3,25,5],[6,10,14],[9,1,26],[12,4,17],[15,13,11],[18,22,2],[21,19,23],[24,7,20]];
const N=3*T.length,V=Array.from({length:N},(_,i)=>i);
assert(T.every(t=>t.every((x,j)=>x%3===j&&!t.includes((x+1)%N))),"not a proper periodic triangle coloring");
function verify(color) {
 const rem=V.filter(v=>v%3!==color),id=new Map(rem.map((v,i)=>[v,i])),cap=[],E=[];
 const n=rem.length;
 for(let i=0;i<n;i++) {
  let v=rem[i],w=rem[(i+1)%n],lab=(v+1)%N;
  if(w!==lab)cap.push([T.findIndex(t=>t[color]===lab),i]);
  E.push([i,(i+1)%n]);
 }
 for(let t of T)E.push(t.filter(x=>x%3!==color).map(v=>id.get(v)));
 const all=(1<<n)-1, edges=E.map(([a,b])=>(1<<a)|(1<<b));
 let M=0,H=0,good=0;
 function recurse(used,m) {
  if(used===all){
   M++;
   const adj=rem.map(()=>[]);
   E.forEach(([u,v],i)=>{if(!(m>>BigInt(i)&1n)){adj[u].push(v);adj[v].push(u);}});
   const visit=new Set([0]);for(let v of visit)for(let w of adj[v])visit.add(w);
   if(visit.size!==n)return;
   H++;
   if(cap.every(([j,c])=>!(m>>BigInt(c)&1n)||!(m>>BigInt(n+j)&1n)))good++;
   return;
  }
  const v=Number((all&~used)&-(all&~used));
  for(let i=0;i<E.length;i++)if((edges[i]&v)&&!(edges[i]&used))recurse(used|edges[i],m|(1n<<BigInt(i)));
 }
 recurse(0,0n);
 // The planted red ring is counted in H and is guard-clean.
 assert(H===[8,24,16][color]&&good===1,"guard count mismatch");
 return {color,matchings:M,hamiltonCycles:H,guardClean:good};
}
const L=[0,1,2,3,4,31,17,18,19,34,23,22,21,20,35,7,6,5,28,25,26,30,9,10,11,12,13,14,15,16,27], visited=new Set(L);
const E=V.map(i=>[i,(i+1)%N]).concat(T.flatMap((t,j)=>t.map(x=>[x,N+j])));
assert(L.length===visited.size&&L.length>V.length&&L.every((x,i)=>E.some(e=>e.includes(x)&&e.includes(L[(i+1)%L.length])))&&E.every(e=>e.some(x=>visited.has(x))),"not a genuine dominating alternate");
console.log({table:[0,1,2].map(verify),longerDominatingCycleLength:L.length});
