"use strict";
const assert=require("node:assert/strict");
const E=[[0,1,0,0],[1,2,0,0],[0,3,0,0],[1,4,0,0],[2,5,0,0],[3,4,1,0],[4,5,0,1]];
const A=[0,3,4,1,0,3,4,1,0,3,4,1,0,3,4,1,0,3,4,1,2,5,4,3,0,1,2,5,4,3,0,1,2,5,4,3,0,1,4,5,2,1,0,3,4,5,2,1,4,3,0,1,4,3,0,1,4,3,0,1,4,5,2,1];
const H=[1,2,5,4,3,0,1,4,3,0,1,2,5,4,1,0,3,4,5,2,1,4,5,2,1,0,3,4,5,2,1,4,3,0,1,4,5,2,1,4,3,0,1,2,5,4,1,0,3,4,1,0,3,4,1,0,3,4,1,2,5,4,3,0];
const list=(n,f)=>Array.from({length:n},(_,i)=>f(i));
function validate(W,m,heis){
 const mod=x=>m?(x%m+m)%m:x, seen=new Set(),pts=[];
 let x=0,y=0,z=0;
 for(let i=0;i<W.length;i++){
  const u=W[i],v=W[(i+1)%W.length],e=E.find(([a,b])=>(a===u&&b===v)||(b===u&&a===v));
  assert(e);const t=[u,mod(x),mod(y),mod(z)].join(":");if(seen.has(t))return null;
  seen.add(t);pts.push([u,x,y,z]);const s=e[0]===u?1:-1;
  if(heis)z+=y*s*e[2];x+=s*e[2];y+=s*e[3];
 }
 if(mod(x)||mod(y)||mod(z))return null;
 let cap=0;
 for(const [v,a,b,c] of pts)for(const [w,d,e,f] of pts)if(v===w)cap=Math.max(cap,Math.abs(a-d),Math.abs(b-e),Math.abs(c-f));
 return {length:W.length,cap};
}
function first(p,h,L){
 const R=list(6,()=>[]);
 for(const [u,v,a,b] of E){R[u].push([v,a,b]);R[v].push([u,-a,-b]);}
 const mod=x=>(x%p+p)%p;
 const key=(u,x,y,z)=>[u,x,y,z].join(":");let prefixes=0,joins=0;
 for(let root=0;root<6;root++){
  const P=[root],K=[key(root,0,0,0)],S=new Set(K),D=new Map();
  function dfs(u,x,y,z,k){
   prefixes++;
   if(!k){
    const t=K.at(-1),B=D.get(t)??[];
    for(const [a,b] of B){joins++;if(b.every(s=>!S.has(s)))return P.concat(a.slice(1,-1).reverse());}
    if(!B.length)D.set(t,B);B.push([P.slice(),K.slice(1,-1)]);return;
   }
   for(const [v,a,b] of R[u]){
    const X=mod(x+a),Y=mod(y+b),Z=h?mod(z+y*a):0,t=key(v,X,Y,Z);
    if(S.has(t))continue;
    S.add(t);P.push(v);K.push(t);
    const w=dfs(v,X,Y,Z,k-1);if(w)return w;
    S.delete(t);P.pop();K.pop();
   }
  }
  const w=dfs(root,0,0,0,L/2);if(w)return {prefixes,joins,w};
 }
 return {prefixes,joins,w:null};
}
for(const W of [A,H]){
 const heis=W===H,q=validate(W,0,heis);assert(q);
 assert(q.cap<7);
 console.log(JSON.stringify({heis,integer:q,mod7:validate(W,7,heis)}));
}
for(const p of [3,5])for(const heis of [false,true]){
 let found=false;
 for(const L of [4,8,16,32,64]){
  const r=first(p,heis,L);console.log(JSON.stringify({p,heis,L,...r}));
  if(r.w){assert(validate(r.w,p,heis));found=true;break;}
 }
 assert(found);
}
