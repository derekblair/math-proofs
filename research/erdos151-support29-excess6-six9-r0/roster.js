'use strict';
const A=require('node:assert/strict'),log=require('node:fs').readFileSync(0,'utf8');
const r=Number(require('node:process').env.R9??4);
const pairs=[];for(let j=0;j<6;j++)for(let i=j-1;i>=0;i--)pairs.push([i,j]);
const E=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)E.push([i,j]);
const ix=(x,y)=>E.findIndex(([a,b])=>a===Math.min(x,y)&&b===Math.max(x,y));
function all(a){return a.length?a.flatMap(v=>all(a.filter(w=>w!==v)).map(x=>[v,...x])):[[]];}
const P=all([0,1,2,3,4,5]), S=new Set(),seen=new Set();
for(let m=0;m<32768;m++){
 if(seen.has(m))continue;
 const adj=Array.from({length:6},()=>Array(6).fill(0));let x=0;
 E.forEach(([i,j],k)=>{if(m>>k&1){adj[i][j]=adj[j][i]=1;x++;}});
 if(x<Math.max(1,r)||x>9||adj.some(row=>row.reduce((a,b)=>a+b,0)>3))continue;
 let okay=true;
 for(let i=0;i<6;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)if(adj[i][j]&&adj[j][k]&&adj[k][i])okay=false;
 if(!okay)continue;
 S.add(m);
 for(const q of P)seen.add(E.reduce((s,[i,j],k)=>s+(adj[q[i]][q[j]]<<k),0));
}
if(r===0){
 const bad=[...S].filter(w=>{
  const N=Array(6).fill(0);
  E.forEach(([a,b],j)=>{if(w>>j&1){N[a]|=1<<b;N[b]|=1<<a;}});
  return E.some(([a,b])=>{let p=0;for(let q=N[a]&N[b];q;q&=q-1)p++;return p>=3;});
 });
 A.deepEqual(bad,[238,954,2012,4060]);for(const q of bad)S.delete(q);
}
const out=[];
for(let o=0;o<2;o++){
 const a=[...log.matchAll(new RegExp('^mask (\\d+) packet '+o+' skeletons (\\d+) ({[^}]+}) unique (\\d+) sha256 ([a-f0-9]{64})$','gm'))];
 const b=[...log.matchAll(new RegExp('^mask (\\d+) completion '+o+' ({[^}]+})$','gm'))];
 A.deepEqual(a.map(l=>+l[1]),[...S]);A.deepEqual(b.map(l=>+l[1]),[...S]);
 const x=a.map(l=>l.slice(1));if(o===0)out.push(x);else A.deepEqual(x,out[0]);
 const q=b.map(l=>JSON.parse(l[2]));
 console.log('mode',o,'masks',S.size,'skeletons',x.reduce((s,l)=>s+ +l[1],0),'source-capacities',x.reduce((s,l)=>s+JSON.parse(l[2]).skeletonRoles,0),'signed words',x.reduce((s,l)=>s+ +l[3],0),'nodes',q.reduce((s,v)=>s+v.nodes,0),'width',Math.max(...q.map(x=>x.max)),'cap',q.reduce((a,b)=>a+b.cap,0),'closed',q.reduce((a,b)=>a+b.closed,0));
}
const t=[...log.matchAll(/^mask (\d+) isomorphism representatives (\d+)$/gm)];
A.deepEqual(t.map(x=>+x[1]),[...S]);
console.log('signed isomorphism representatives',t.reduce((s,l)=>s+ +l[2],0));
A(log.includes('PASS six degree-nine scoped bridge projection r='+r+'\n'));
for(let o=0;o<2;o++)A(log.includes('Fano flag positive signed typed-completion passes mode '+o+'\n'));
console.log('PASS exact high-mask orbits and both-mode statuses, r='+r);
