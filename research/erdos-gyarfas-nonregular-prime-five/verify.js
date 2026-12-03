"use strict";
const fs=require("node:fs"), assert=require("node:assert/strict");
const {ind,modu}=JSON.parse(fs.readFileSync(process.argv[2]??"charts.json","utf8"));
const E={"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]]};
const m=(x,p)=>(x%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const range=n=>Array.from({length:n},(_,i)=>i);
const compose=(f,g)=>g.map(v=>f[v]);
function word({name,W}){
 assert(E[name]&&W.length===64);let x=0,y=0,z=0;const A=[];
 const labels=W.map((v,i)=>{
  const w=W[(i+1)%W.length],e=E[name].find(([a,b])=>(a===v&&b===w)||(a===w&&b===v));
  assert(e);A.push([v,x,y,z]);const k=e[2]*(e[0]===v?1:-1);
  if(Math.abs(k)===1)x+=Math.sign(k);
  if(Math.abs(k)===2){z+=x*Math.sign(k);y+=Math.sign(k);}return k;
 });
 assert.deepEqual([x,y,z],[0,0,0]);return {labels,A};
}
function someStart(W,labels,moves){
 for(const s of range(moves[0].length)){
  let j=s,seen=new Set();
  for(let k=0;k<W.length;k++){
   const h=W[k]+"/"+j;if(seen.has(h))break;seen.add(h);j=moves[labels[k]+2][j];
  }
  if(seen.size===W.length&&j===s)return true;
 }
 return false;
}
// Upper Heisenberg group; build cosets by independent left reachability.
function heis(a,b){
 const mul=([x,y,z],[u,v,w])=>[m(x+u,5),m(y+v,5),m(z+w+x*v,5)];
 const id=([x,y,z])=>x+5*y+25*z,unid=t=>[t%5,Math.floor(t/5)%5,Math.floor(t/25)];
 const F=[1,2,3,4,5].map((_,i)=>i),gens=[[0,4,0],[4,0,0],[0,0,0],[1,0,0],[0,1,0]];
 const cos=range(125).map(t=>{let v=unid(t),best=t;for(const _ of F){best=Math.min(best,id(v));v=mul([a,b,0],v);}return best;});
 // Numeric sheet labels can be sparse; dense reindex ensures every tried root is real.
 const keys=[...new Set(cos)].sort((x,y)=>x-y),idx=t=>keys.indexOf(cos[t]);
 assert.equal(keys.length,25);
 return gens.map(g=>keys.map(t=>idx(id(mul(unid(t),g)))));
}
function affine(a,l){
 const id=range(25),t=id.map(s=>m(s+1,25)),d=id.map(s=>m(6*s,25));
 let q=id,h=id;for(let i=0;i<a;i++)q=compose(t,q);for(let i=0;i<l;i++)h=compose(d,h);
 const v=compose(q,h),inv=x=>id.map(i=>x.indexOf(i));return [inv(v),inv(t),id,t,v];
}
const hasI=new Set(),hasM=new Set();let maxdet=0,relPairs=0;
for(const row of ind){
 const {name,hx,hy,W}=row,key=[name,hx,hy].join(":");assert(!hasI.has(key));hasI.add(key);
 const {labels,A}=word(row);assert(someStart(W,labels,heis(hx,hy)));
 const D=[];
 for(let j=0;j<A.length;j++)for(let i=0;i<j;i++)if(A[i][0]===A[j][0]){
  const x=A[i][1]-A[j][1],y=A[i][2]-A[j][2],z=A[i][3]-A[j][3];relPairs++;
  if(x===0&&y===0){assert(m(z,5)!==0);continue;}
  const g=gcd(x,y);assert(m(g,5)!==0);D.push([x/g,y/g]);
 }
 for(let j=0;j<D.length;j++)for(let i=0;i<j;i++){
  const det=Math.abs(D[i][0]*D[j][1]-D[i][1]*D[j][0]);assert(det<25);maxdet=Math.max(maxdet,det);
 }
}
for(const row of modu){
 const {name,l,a,W}=row,key=[name,l,a].join(":");assert(!hasM.has(key));hasM.add(key);
 const {labels}=word(row);assert(someStart(W,labels,affine(a,l)),key);
}
for(const name of Object.keys(E)){
 for(const [a,b]of [[0,1],...range(5).map(y=>[1,y])])assert(hasI.has([name,a,b].join(":")));
 for(const l of [1,2,3,4])for(const a of range(5))assert(hasM.has([name,l,a].join(":")));
}
assert.equal(hasI.size,18);assert.equal(hasM.size,60);console.log(JSON.stringify({independent:hasI.size,modular25:hasM.size,maxdet,relPairs,dyadicLength:64}));
