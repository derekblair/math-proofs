'use strict';
const {canonical}=require('./canonical');
function perms(X){return X.length?X.flatMap(x=>perms(X.filter(y=>y!==x)).map(Y=>[x,...Y])):[[]];}
const pair=[0,1,2,3].flatMap(i=>[0,1,2,3].filter(j=>i<j).map(j=>(1<<i)|(1<<j)));
const action=perms([0,1,2,3]).map(pi=>pair.map(m=>pair.indexOf(pi.reduce((n,x,i)=>n|(((m>>i)&1)<<x),0))));
function image(W,pi){const H=Array(6);pi.forEach((i,j)=>H[i]=W[j]);return H;}
function canonicalPlanes(W){
 const deg=Array.from({length:9},(_,i)=>W.map(g=>g.filter(t=>t.includes(i)).length));
 let minReflect=null, K=[];
 for(const pi of action){
  const refl=deg.map(d=>image(d,pi).join('')).sort().join(',');
  if(minReflect===null||refl<minReflect){minReflect=refl;K=[pi];}
  else if(refl===minReflect)K.push(pi);
 }
 let best=null,nodes=0;
 for(const pi of K){
  const z=canonical(image(W,pi));nodes+=z.nodes;
  if(best===null||z.key<best)best=z.key;
 }
 return {key:best,nodes,planeCandidates:K.length};
}
module.exports={canonicalPlanes,action,image};
