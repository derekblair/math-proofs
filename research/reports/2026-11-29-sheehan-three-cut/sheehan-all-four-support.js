'use strict';
(function(){
const assert=require('node:assert/strict'),n=15, blue=[[11,0,13],[6,3,1,4],[12,7,14,9],[2,8,5,10]];
const edges=Array.from({length:n},(_,i)=>[i,(i+1)%n,-1]);
blue.forEach((cycle,b)=>cycle.forEach((x,i)=>edges.push([x,cycle[(i+1)%cycle.length],b])));
const inc=Array.from({length:n},()=>[]), seen=new Set();
for(const [i,[u,v]] of edges.entries()){const k=Math.min(u,v)*n+Math.max(u,v);assert(u!==v&&!seen.has(k));seen.add(k);inc[u].push(i);inc[v].push(i);}
assert(inc.every(a=>a.length===4));
const A=Array(16).fill(0);
let checks=0;
function enumerate(forbid){
 const values=new Int8Array(edges.length);
 for(const [i,e] of edges.entries())if(e[2]===forbid)values[i]=-1;
 function f(a){checks++;let changed;
 do {
 changed=false;
 for(const row of inc){
  const cnt=row.filter(i=>a[i]===1).length,unk=row.filter(i=>!a[i]);
  if(cnt>2||cnt+unk.length<2)return 0;
  if(unk.length&&(cnt===2||cnt+unk.length===2)){
   for(const i of unk)a[i]=cnt===2?-1:1;changed=true;
  }
 }
 }while(changed);
 let row=inc.filter(x=>x.some(i=>a[i]===0)).sort((u,v)=>u.filter(i=>!a[i]).length-v.filter(i=>!a[i]).length)[0];
 if(row){const i=row.find(i=>!a[i]);const b=a.slice();a[i]=1;b[i]=-1;return f(a)+f(b);}
 const vis=new Set([0]),q=[0];let support=0;
 for(let i=0;i<q.length;i++)for(const k of inc[q[i]])if(a[k]===1){const [u,v,c]=edges[k];const j=u^v^q[i];if(c>=0)support|=1<<c;if(!vis.has(j)){vis.add(j);q.push(j);}}
 if(q.length!==n)return 0;
 if(forbid===-2)A[support]++;
 return 1;
 }
 return f(values);
}
const total=enumerate(-2), protectedCounts=blue.map((_,i)=>enumerate(i));
assert.deepEqual(A,[1,...Array(14).fill(0),370]);assert.deepEqual(protectedCounts,[1,1,1,1]);assert(total===371);
let min=Infinity, cutChecks=0;
for(let mask=1;mask<(1<<n)-1;mask++)if((mask&(mask-1))&&(((1<<n)-1-mask)&((1<<n)-2-mask))){
 min=Math.min(min,edges.filter(([a,b])=>((mask>>a)^(mask>>b))&1).length);cutChecks++;
}
assert(min===6);console.log({total,protectedCounts,min,checks,cutChecks});
})();
