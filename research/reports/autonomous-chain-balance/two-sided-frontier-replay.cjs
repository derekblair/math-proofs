"use strict";
const assert=require("node:assert/strict");
const fixtures=[{"d":[0,0,0,1,9,25,7,127,63,511,319,59,2107,2047,16383,7679],"chains":[[0,3,4,5,11,12,15],[1,6,7,9,14],[2,8,10,13]],"pairs":[[5,6],[6,11],[6,8],[1,4],[2,4]],"a0":4,"at":5,"b":6,"E":36675,"C":[24705,26250,25535,25218,24489]},{"d":[0,1,1,7,5,3,39,103,111,495,1007,247,2559,8191,6655,23551,65535,56319],"chains":[[0,5,6,7,12,14,17],[1,3,8,9,10,13,16],[2,4,11,15]],"pairs":[[7,8],[8,12],[8,11],[3,7],[4,7]],"a0":7,"at":7,"b":8,"E":13015,"C":[8897,13015,9751,10204,8922]}];
const checks={extensions:0, slides:0, fixtures:0};
function certify({d,chains,pairs,a0,at,b,E,C}, expected){
 const n=d.length, all=(1<<n)-1, words=[];
 assert.equal(chains.flat().sort((a,b)=>a-b).join(","),Array.from({length:n},(_,i)=>i).join(","));
 for(const h of chains) for(let i=1;i<h.length;i++) assert(d[h[i]]&(1<<h[i-1]));
 for(let a=a0;a<=at;a++){
   assert(!(d[b]&(1<<a))); assert(!(d[a]&(1<<b)));
 }
 function walk(m,w){
   if(m===all){words.push(w);return;}
   for(let v=0;v<n;v++)if(!(m&(1<<v))&&!(d[v]&~m))walk(m|1<<v,[...w,v]);
 }
 walk(0,[]); checks.extensions+=words.length; ++checks.fixtures;
 const wset=new Set(words.map(w=>w.join(","))), mov=new Set();
 assert.equal(words.length,E);
 const v=Array(32).fill(0),P=Array.from({length:n},()=>Array(n).fill(0));
 for(const w of words){
   const r=[];w.forEach((x,i)=>r[x]=i);
   const f=pairs.reduce((m,[x,y],j)=>m|((+(r[x]<r[y]))<<j),0); ++v[f];
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)++P[w[i]][w[j]];
   if(f===31){
     assert.deepEqual(w.slice(r[b]-(at-a0+1),r[b]),Array.from({length:at-a0+1},(_,i)=>a0+i));
     for(let i=a0;i<=at;i++){
       const x=w.filter(u=>u!==b);x.splice(x.indexOf(i),0,b);
       const key=x.join(",");assert(wset.has(key)&&!mov.has(key));mov.add(key);++checks.slides;
     }
   }
 }
 const c=m=>v.reduce((s,x,i)=>(i&m)===m?s+x:s,0);
 assert.deepEqual(Array.from({length:5},(_,i)=>c(1<<i)),C);
 assert(C.every(x=>3*x>2*E));
 const path=Array.from({length:n},(_,i)=>i).sort((i,j)=>P[i][j]>E/2?-1:1);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)assert(2*P[path[i]][path[j]]>E);
 assert.deepEqual(path.slice(path.indexOf(a0),path.indexOf(a0)+(at-a0+2)),Array.from({length:at-a0+2},(_,i)=>a0+i));
 assert(P.flat().some(x=>3*x>=E&&3*x<=2*E)); // not a conjecture counterexample
 const obs=[1,7,25,31].map(c);
 assert.deepEqual(obs,expected);
 assert.equal(mov.size,(at-a0+1)*c(31));
 assert(mov.size<=E-c(1));
 return obs;
}
certify(fixtures[0],[24705,9450,9396,3780]);
const [p,u,l,q]=certify(fixtures[1],[8897,5633,4158,2574]);
assert(p*q<u*l);
console.log(JSON.stringify(checks));
