"use strict";
const fs=require("node:fs"), assert=require("node:assert/strict");
const {generic,ind,modu}=JSON.parse(fs.readFileSync(process.argv[2]??"charts.json","utf8"));
const E={tetra:[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]]};
const m=(x,p)=>(x%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const range=n=>Array.from({length:n},(_,i)=>i);
const compose=(f,g)=>g.map(v=>f[v]);
function word({name,W}){
 assert(E[name]&&W.length===32);let x=0,y=0,z=0;const A=[];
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
assert.equal(hasI.size,6);assert.equal(hasM.size,20);

const X=word({name:"tetra",W:generic}).A;
const pgcd=(a,b)=>b?pgcd(b,a%b):Math.abs(a),m0=([x,y,z],[a,b,c])=>[x+a,y+b,z+c+x*b],inv=([x,y,z])=>[-x,-y,-z+x*y];
const groups=new Map();let maxC=0;
for(let j=0;j<X.length;j++)for(let i=0;i<j;i++)if(X[i][0]===X[j][0]){
 const [x,y,z]=m0(X[i].slice(1),inv(X[j].slice(1)));
 if(!x&&!y){assert(z&&Math.abs(z)<5);maxC=Math.max(maxC,Math.abs(z));continue;}
 let k=pgcd(x,y);if(x<0||x===0&&y<0)k=-k;
 const a=x/k,b=y/k,t=z-a*b*k*(k-1)/2,f=pgcd(t,k);
 const Q=groups.get([a,b].join())??[new Set(),new Set()];
 Q[k%3?0:1].add([t*Math.sign(k)/f,Math.abs(k)/f].join("/"));
 assert(k%5&&k%7);if(k%3===0)assert.equal(Math.abs(k),3);
 groups.set([a,b].join(),Q);
}
const V=[...groups.keys()].map(d=>d.split(",").map(Number));let Gdet=0;
for(let i=0;i<V.length;i++)for(let j=0;j<i;j++)Gdet=Math.max(Gdet,Math.abs(V[i][0]*V[j][1]-V[i][1]*V[j][0]));
assert(Gdet<11);assert(Math.max(...[...groups.values()].map(Q=>new Set([...Q[0],...Q[1]]).size))<=5);
function bounds(p){
 const M=new Map();let irregular=0;
 for(const [key,[s,t]]of groups){
  const [a,b]=key.split(",").map(Number),fac=a%p?range(p).find(u=>m(u*a,p)===1):null,r=fac===null?"∞":String(m(fac*b,p));
  const w=M.get(r)??0;M.set(r,w+(p===3?s.size:new Set([...s,...t]).size));
  if(p===3&&t.size){assert.equal(r,"0");irregular+=3*t.size;}
 }
 if(p===3){assert(irregular===3);assert(M.get("0")+irregular<9);assert([...M].filter(([k])=>k!=="0").every(([,n])=>n<9));}
 return [...M].sort((a,b)=>a[0].localeCompare(b[0]));
}
const b3=bounds(3),b5=bounds(5),b7=bounds(7);assert(Math.max(...b7.map(x=>x[1]))<7&&Math.max(...b5.map(x=>x[1]))<25);
console.log(JSON.stringify({independent:hasI.size,modular25:hasM.size,maxdet,relPairs,dyadicLength:32,genericDet:Gdet,maxCentralDifference:maxC,b3,b5,b7}));
