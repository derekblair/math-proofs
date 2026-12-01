"use strict";
const assert=require("node:assert/strict");
function eid(a,b,n){return Math.min(a,b)*n+Math.max(a,b);}
function cycle(a){return a.map((x,i)=>[x,a[(i+1)%a.length]]);}
function checkPatch(n,red,cut,blue){
 const C=new Set(cut.map(e=>eid(...e,n))),Y=new Set(blue.map(e=>eid(...e,n)));
 assert.equal(C.size,cut.length);assert.equal(Y.size,blue.length);
 const adj=Array.from({length:n},()=>[]);
 for(const [a,b] of red.filter(e=>!C.has(eid(...e,n))).concat(blue)){adj[a].push(b);adj[b].push(a);}
 for(let v=0;v<n;v++)assert.equal(adj[v].length,2);
 const seen=new Uint8Array(n);let comp=0;
 for(let i=0;i<n;i++)if(!seen[i]){comp++;const s=[i];seen[i]=1;while(s.length){const x=s.pop();for(const y of adj[x])if(!seen[y]){seen[y]=1;s.push(y);}}}
 assert.equal(adj[0].includes(n-1),true);return comp;
}
let checks=0,large=0,seed=0x8a1b6a5f;
for(const s of [...Array.from({length:11},(_,i)=>i+2),20,32,64,128,256]){
 const n=4*s+4,red=cycle(Array.from({length:n},(_,i)=>i)),F=Array.from({length:2*s},(_,i)=>[i,4*s-i]);
 const e1=[0,4*s,2*s],e2=F.filter((e,i)=>i>0&&i%2===0).flat().concat(4*s+2);
 const odd=[4*s-1,1,2*s+1,2*s-1].concat(F.filter((e,i)=>i%2===1&&i!==1&&i!==2*s-1).flat(),4*s+1,4*s+3);
 const B=[e1,e2,odd].flatMap(cycle);
 assert.equal(new Set([e1,e2,odd].flat()).size,n);
 assert.equal(new Set(red.concat(B).map(e=>eid(...e,n))).size,2*n);
 const bset=new Set(B.map(e=>eid(...e,n)));
 for(const e of F)assert.equal(bset.has(eid(...e,n)),true);
 for(const e of [[0,2*s],[1,2*s+1]])assert.equal(bset.has(eid(...e,n)),true);
 assert.equal(checkPatch(n,red,[[0,1],[2*s,2*s+1]],[[0,2*s],[1,2*s+1]]),1);
 const exhaust=s<=12,reps=exhaust?2**s-1:92;
 for(let ti=1;ti<=reps;ti++){
  const cut=[],add=[];
  for(let j=0;j<s;j++){
   seed=(Math.imul(seed,1664525)+1013904223)>>>0;
   const active=exhaust?((ti>>j)&1):((seed>>27)&1);
   if(active){cut.push([2*j,2*j+1],[4*s-2*j-1,4*s-2*j]);add.push(F[2*j],F[2*j+1]);}
  }
  assert.equal(checkPatch(n,red,cut,add),1+cut.length/2);checks++;if(!exhaust)large++;
 }
}
console.log(JSON.stringify({checks,large,largest:1028}));
