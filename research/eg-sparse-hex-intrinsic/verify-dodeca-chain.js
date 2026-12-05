// Exact graph-only separation of sufficient conditions, not a new cycle census result.
"use strict";
const assert=require("node:assert/strict");
function undirectedCycles(adj,d){
 const out=[];
 for(let a=0;a<adj.length;a++){
  const path=[a], used=new Set(path);
  function go(v){
   if(path.length===d){
    if(adj[v].includes(a)&&path[1]<v)out.push(path.slice());
    return;
   }
   for(const w of adj[v])if(w>a&&!used.has(w)){
    used.add(w);path.push(w);go(w);path.pop();used.delete(w);
   }
  }
  go(a);
 }
 return out;
}
function graph(){
 const a=Array.from({length:20},()=>[]);
 function add(x,y){a[x].push(y);a[y].push(x);}
 for(let x=0;x<10;x++){
  add(x,(x+1)%10);add(x,x+10);add(x+10,10+(x+2)%10);
 }
 return a;
}
const base=graph(),pents=undirectedCycles(base,5);
assert.equal(pents.length,12);
const darts=c=>c.map((v,i)=>[v,c[(i+1)%c.length]]);
const edge=(x,y)=>x<y?x+","+y:y+","+x;
const use=new Map;
pents.forEach((c,i)=>darts(c).forEach(([u,v])=>{
 const k=edge(u,v);if(!use.has(k))use.set(k,[]);
 use.get(k).push([i,u<v?1:-1]);
}));
assert.equal(use.size,30);
for(const q of use.values())assert.equal(q.length,2);
const sign=[1];
while(sign.filter(Boolean).length<12){
 const old=sign.filter(Boolean).length;
 for(const [[i,a],[j,b]] of use.values()) {
  if(sign[i]&&!sign[j])sign[j]=-a*b*sign[i];
  if(sign[j]&&!sign[i])sign[i]=-a*b*sign[j];
 }
 assert.notEqual(sign.filter(Boolean).length,old);
}
for(const [[i,a],[j,b]] of use.values())assert.equal(a*sign[i],-b*sign[j]);
const turn=base.map(()=>new Map());
pents.forEach((p,i)=>{
 const c=sign[i]===1?p:p.slice().reverse();
 c.forEach((v,j)=>turn[v].set(c[(j+4)%5],c[(j+1)%5]));
});
const ports=base.map((ns,v)=>{
 const a=ns[0],b=turn[v].get(a),c=turn[v].get(b);
 assert.equal(new Set([a,b,c]).size,3);
 assert.equal(turn[v].get(c),a);
 return [a,b,c];
});
function countFaces(a){
 const seen=new Set;let tally=0;
 for(let x=0;x<a.length;x++)for(const y of a[x]){
  if(seen.has(x+","+y))continue;tally++;
  let u=x,v=y;
  do{
   const key=u+","+v;
   assert(!seen.has(key));
   seen.add(key);
   const idx=a[v].indexOf(u);assert(idx>=0);
   [u,v]=[v,a[v][(idx+1)%3]];
  }while(u!==x||v!==y);
 }
 assert.equal(seen.size,3*a.length);
 return tally;
}
function replace(q,v,x,y){const k=q[v].indexOf(x);assert(k>=0);q[v][k]=y;}
function chain(k){
 const a=[];
 for(let i=0;i<k;i++)for(const q of ports)a.push(q.map(x=>20*i+x));
 for(let i=0;i<k-1;i++){
  const x=20*i+1, y=x+10, u=20*(i+1),v=u+10;
  replace(a,x,y,u);replace(a,y,x,v);replace(a,u,v,x);replace(a,v,u,y);
 }
 return a;
}
for(let k=1;k<=12;k++){
 const a=chain(k),n=a.length;
 a.forEach((q,v)=>{assert.equal(new Set(q).size,3);assert(!q.includes(v));q.forEach(u=>assert(a[u].includes(v)));});
 const connected=new Set([0]); const todo=[0];
 for(let i=0;i<todo.length;i++)for(const j of a[todo[i]])if(!connected.has(j)){connected.add(j);todo.push(j);}
 assert.equal(connected.size,n);
 assert.equal(countFaces(a),10*k+2);
 for(const d of [3,4,6])assert.equal(undirectedCycles(a,d).length,0);
 assert(undirectedCycles(a,8).length>0);
 for(let i=0;i<k;i++)for(let r=0;r<2;r++)for(let j=0;j<5;j++){
  const b=20*i+10+r;
  assert(a[b+2*j].includes(b+(2*j+2)%10));
 }
}
console.log("12 connected exact dodecahedral chain controls PASS (C6-free, girth5, signed sphere chi2, >=2k vertex-disjoint C5)");
