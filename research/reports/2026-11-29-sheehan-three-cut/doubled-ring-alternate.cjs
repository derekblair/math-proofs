"use strict";
const assert=require("node:assert/strict");

const key=(u,v)=>u<v?u+","+v:v+","+u;
const cross=([a,b],[c,d])=>(a<c&&c<b)!==(a<d&&d<b);
const range=n=>Array.from({length:n},(_,i)=>i);
const next=(i,n)=>(i+1)%n;

function check(w,S){
 const n=w.length, m=Math.max(...w)+1;
 assert(S.length>0 && S.length===new Set(S).size);
 const d=Array(n).fill(0),feet=Array.from({length:m},()=>[]);
 const edges=[],used=new Set(S);
 for(const i of S){++d[i];++d[next(i,n)];}
 assert(d.every(x=>x<=1));
 for(let i=0;i<n;i++){
   if(d[i])feet[w[i]].push(i);
   if(!used.has(i))edges.push([i,next(i,n)]);
 }
 for(let j=0;j<m;j++){
   const p=feet[j];
   assert(p.length===0||p.length===2);
   if(p.length===2)for(const i of p)edges.push([i,n+j]);
 }
 const adj=Array.from({length:n+m},()=>[]);
 for(const [x,y] of edges){adj[x].push(y);adj[y].push(x);}
 assert(adj.every((c,i)=>c.length===2||(i>=n&&c.length===0)));
 const stack=[0],seen=new Set([0]);
 while(stack.length)for(const v of adj[stack.pop()])if(!seen.has(v)){seen.add(v);stack.push(v);}
 assert(adj.every((c,i)=>!c.length||seen.has(i)));
 // Construct the distinct Hamilton cycle of the line graph explicitly.
 const all=w.flatMap((x,i)=>[[i,next(i,n)],[i,n+x]]);
 const label=new Map(all.map(([u,v],i)=>[key(u,v),i]));
 const cw=[0];let before=-1,at=0;
 do{const u=adj[at].find(v=>v!==before);before=at;at=u;
    if(at!==0)cw.push(at);}while(at!==0);
 const usedLabels=new Set(cw.map((u,j)=>label.get(key(u,cw[next(j,cw.length)]))));
 const spare=new Map;
 for(let j=0;j<all.length;j++)if(!usedLabels.has(j)){
   const u=all[j].find(v=>seen.has(v));assert(u!==undefined&&!spare.has(u));spare.set(u,j);
 }
 const ham=cw.flatMap((u,j)=>[spare.get(u),label.get(key(u,cw[next(j,cw.length)]))].filter(x=>x!==undefined));
 assert(ham.length===2*n&&new Set(ham).size===2*n);
 assert(ham.every((x,i)=>all[x].some(v=>all[ham[next(i,ham.length)]].includes(v))));
 assert(ham.some((x,i)=>x%2===1&&ham[next(i,ham.length)]%2===1));
 return S.length;
}

function repeatedPath(label,tree){
 const first=new Map;let s=null,t=null;
 for(let x=0;x<label.length;x++){
   const z=label[x];
   if(first.has(z)){s=first.get(z);t=x;break;}
   first.set(z,x);
 }
 assert(s!==null&&t!==null);
 const dad=Array(label.length).fill(null),q=[s];dad[s]=s;
 for(let i=0;i<q.length&&dad[t]===null;i++)
   for(const v of tree[q[i]])if(dad[v]===null){dad[v]=q[i];q.push(v);}
 const path=[t];
 while(path.at(-1)!==s)path.push(dad[path.at(-1)]);
 path.reverse();first.clear();
 for(let i=0;i<path.length;i++){
    const z=label[path[i]];
    if(first.has(z)){const j=first.get(z);return path.slice(j,i).map((v,k)=>[v,path[j+k+1]]);}
    first.set(z,i);
 }
 assert.fail("repeated label disappeared");
}

function alternate(w){
 const n=w.length,E=new Map,oriented=new Map;
 for(let i=0;i<n;i++){
   const a=w[i],b=w[next(i,n)];
   if(a===b)return ["loop",[i]];
   const d=a+","+b;if(oriented.has(d))return ["parallel",[oriented.get(d),i]];oriented.set(d,i);
   const k=key(a,b);if(!E.has(k))E.set(k,{uv:[a,b],occ:[]});
   E.get(k).occ.push(i);
 }
 const es=[...E.values()];
 for(const {uv:[a,b],occ:p} of es){
   assert.equal(p.length,2);
   if(w[p[0]]===w[p[1]])return ["parallel",p];
 }
 const at=new Map;
 for(const e of es)for(const i of e.occ)at.set(i,e);
 const stack=[];
 for(let i=0;i<n;i++){
   const e=at.get(i);
   if(e.occ[0]===i){stack.push(e);continue;}
   const f=stack.at(-1);
   if(e===f){stack.pop();continue;}
   assert(cross(e.occ,f.occ));
   function disjoint(x,y){return x.uv.every(v=>!y.uv.includes(v));}
   // Adjacent-only crossing neighborhoods force a diamond. If e
   // and a crossing neighbor f both have this property, H is K4.
   for(const a of es.length===6?es:[e,f]){
     const b=es.find(b=>disjoint(a,b)&&cross(a.occ,b.occ));
     if(b)return ["cross",a.occ.concat(b.occ)];
   }
   assert.fail("crossing must have a disjoint crossing witness");
 }
 const label=[w[0]],tree=[[]],opened=new Map,frames=[0],dart=new Map;
 for(let i=0;i<n;i++){
   const u=w[i],v=w[next(i,n)],k=key(u,v),x=frames.at(-1);
   assert.equal(label[x],u);
   if(!opened.has(k)){
     const y=label.length;
     label.push(v);tree[x].push(y);tree.push([x]);
     frames.push(y);opened.set(k,y);dart.set(x+","+y,i);
   }else{
     assert.equal(opened.get(k),frames.pop());
     const y=frames.at(-1);assert.equal(label[y],v);dart.set(x+","+y,i);
   }
 }
 assert.equal(frames.length,1);
 const path=repeatedPath(label,tree);
 assert(path&&path.length>=3);
 return ["tree",path.map(([a,b],i)=>dart.get(i%2===0?a+","+b:b+","+a))];
}

function euler(raw,n,shuf){
 const adj=Array.from({length:n},()=>[]);
 for(const [a,b] of raw)adj[a].push(b);
 for(const q of adj)shuf(q);
 const stack=[0],out=[];
 while(stack.length){
   const a=stack.at(-1);
   if(adj[a].length)stack.push(adj[a].pop());else out.push(stack.pop());
 }
 assert.equal(out.length,raw.length+1);
 return out.reverse().slice(0,-1);
}
const gp=(n,k)=>range(n).flatMap(i=>[[i,next(i,n)],[i,n+i],[n+i,n+(i+k)%n]]);
const pet=gp(5,2);
let seed=746153;
const R=n=>Math.floor((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296*n);
function shuffle(a){for(let i=a.length-1;i>0;i--){const j=R(i+1);[a[i],a[j]]=[a[j],a[i]];}}
function buildTree(es,n,acyclic){
 const adj=Array.from({length:n},()=>[]);
 for(const [u,v] of es){adj[u].push(v);adj[v].push(u);}
 adj.forEach(shuffle);
 const dad=Array(n).fill(-1),used=new Set;
 dad[0]=0;const todo=[0];
 for(let i=0;i<todo.length;i++)for(const v of adj[todo[i]])if(dad[v]===-1){
   dad[v]=todo[i];used.add(key(dad[v],v));todo.push(v);
 }
 assert.equal(todo.length,n);
 const extra=es.filter(([u,v])=>!used.has(key(u,v)));
 if(!acyclic){
   const [u,v]=extra[0],anc=new Set([u]);let h=u;while(h!==0){h=dad[h];anc.add(h);}
   const chain=[];let a=v;while(!anc.has(a)){chain.push(a);a=dad[a];}chain.push(a);
   const up=[];h=u;while(h!==a){up.push(h);h=dad[h];}
   const cycle=up.concat(chain.reverse()),or=new Map(cycle.map((x,i)=>[key(x,cycle[next(i,cycle.length)]),[x,cycle[next(i,cycle.length)]]]));
   return euler(es.flatMap(([u,v])=>or.has(key(u,v))?Array(2).fill(or.get(key(u,v))):[[u,v],[v,u]]),n,shuffle);
 }
 const tr=Array.from({length:n},()=>[]),label=range(n);
 for(const [u,v] of es)
   if(used.has(key(u,v))){tr[u].push(v);tr[v].push(u);}
   else {
     const [a,b]=R(2)?[u,v]:[v,u];const h=label.length;
     label.push(b);tr[a].push(h);tr.push([a]);
   }
 tr.forEach(shuffle);
 const w=[];
 function visit(u,p){for(const v of tr[u])if(v!==p){w.push(label[u]);visit(v,u);w.push(label[v]);}}
 visit(0,-1);
 return w;
}

const stats={loop:0,parallel:0,cross:0,tree:0,maxRemoved:0,maxRingSize:0};
function verify(w,desired){
 const [kind,removed]=alternate(w);
 if(desired)assert.equal(kind,desired);
 const len=check(w,removed);
 ++stats[kind];stats.maxRemoved=Math.max(stats.maxRemoved,len);stats.maxRingSize=Math.max(stats.maxRingSize,w.length);
}
// Exactly all anchored directed Euler circuits of bidirected K4.
let k4=0;const bit=(u,v)=>1<<(4*u+v);
function anchored(w,d){
 if(w.length===12){
   if(w.at(-1)!==0&&!(d&bit(w.at(-1),0))){verify(w);++k4;}
   return;
 }
 const u=w.at(-1);
 for(let v=0;v<4;v++)if(u!==v&&!(d&bit(u,v)))anchored([...w,v],d|bit(u,v));
}
anchored([0,1],bit(0,1));assert.equal(k4,256);
verify([0,0,1,0,1,1],"loop");verify([0,1,0,1,0,1],"parallel");
for(let n=5;n<=34;n++)for(let k=1;k<=Math.min(4,(n-1)>>1);k++){
 const es=gp(n,k);
 verify(buildTree(es,2*n,true),"tree");
 verify(buildTree(es,2*n,false),"parallel");
 for(let rep=0;rep<3;rep++)verify(euler(es.flatMap(([a,b])=>[[a,b],[b,a]]),2*n,shuffle));
}
console.log(JSON.stringify({k4,...stats}));
