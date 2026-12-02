"use strict";
const assert=(ok,tag)=>{if(!ok)throw Error(tag);};
const labels=n=>Array.from({length:n},(_,i)=>i), ring=V=>V.map((u,i)=>[u,V[(i+1)%V.length]]);
const key=(a,b)=>Math.min(a,b)+","+Math.max(a,b);
const visible=[[0,1],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8]];
const F=[0,6,3,7,5,8,1,4,2], P=ring(F), R=labels(9);
function neigh(E,n){const a=labels(n).map(()=>[]);for(let [u,v] of E){a[u].push(v);a[v].push(u);}return a;}
let admissible=0,independent=0;
const B=neigh(P,9);
for(let i=1;i<512;i++){
 const inS=v=>Boolean(i>>v&1);
 if(visible.some(([u,v])=>inS(u)&&inS(v)))continue;
 independent++;
 if(visible.every(([u,v])=>(!inS(u)||B[v].some(inS))&&(!inS(v)||B[u].some(inS))))admissible++;
}
assert(independent===101&&admissible===0,"odd block must refute all nonempty guards");
const localQ=[[0,9,1],[2,4,11,10,3,6,13,12,5,7,14,15,8]];
const original=[[0,9,1],[2,10,3,11,4,12,5,13,6,14,7,15,8]];
const localIDs=[9,10,11,12,13,14,15];
const localEdges=new Set(P.concat(visible.flatMap(([u,v],i)=>[[u,localIDs[i]],[v,localIDs[i]]]),visible.slice(1,-1).map((_, i)=>[10+i,11+i])).map(e=>key(...e)));
assert(new Set(localQ.flat()).size===16&&localQ.every((a,i)=>a[0]===original[i][0]&&a.at(-1)===original[i].at(-1)&&a.slice(1).every((v,j)=>localEdges.has(key(a[j],v)))),"bad explicit alternate patch");
function test(q){
 const n=9*q, m=2*n, short=labels(q).flatMap(i=>[9*i,9*i+1]), long=labels(q).flatMap(i=>labels(7).map(v=>9*i+2+v)), order=short.concat(long);
 const slot=new Map(order.map((v,i)=>[v,n+i]));
 const H=order.flatMap(v=>[v,slot.get(v)]);
 const E=ring(H).concat(ring(order.map(v=>slot.get(v))),labels(q).flatMap(i=>P.map(([v,w])=>[9*i+v,9*i+w])));
 const seen=new Set(E.map(e=>key(...e))), A=neigh(E,m);
 assert(seen.size===2*m&&A.every(l=>l.length===4),"bad quartic");
 const trans=v=>v<9?v:slot.get(visible[v-9][0]);
 function splice(V,path,newPath){let j=V.indexOf(path[0]);assert(j>=0&&path.every((x,k)=>V[j+k]===x),"wrong local path");V.splice(j,path.length,...newPath);}
 const alt=[...H];localQ.forEach((l,i)=>splice(alt,original[i].map(trans),l.map(trans)));
 assert(new Set(alt).size===m&&ring(alt).every(e=>seen.has(key(...e)))&&ring(alt).some(([u,v])=>u<n&&v<n),"global alternate failed");
 const ex=labels(m), removed=new Uint8Array(m), qc=new Uint16Array(m), stamp=new Uint32Array(m);
 let triples=0;
 function connected(){
  const tag=++triples;
  qc[0]=ex.find(v=>!removed[v]);stamp[qc[0]]=tag;
  let length=1;
  for(let i=0;i<length;i++)for(let j of A[qc[i]])if(!removed[j]&&stamp[j]!==tag){stamp[j]=tag;qc[length++]=j;}
  return length===m-3;
 }
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let k=j+1;k<m;k++){
  removed[i]=removed[j]=removed[k]=1;assert(connected(),"found triple separating graph");removed[i]=removed[j]=removed[k]=0;
 }
 let intervals=0;
 for(let i=0;i<n;i++)for(let l=1;l<n;l++){
  let d=new Set(labels(l).map(x=>order[(i+x)%n]));
  assert(labels(q).some(i=>labels(9).some(k=>d.has(i*9+k))&&labels(9).some(k=>!d.has(i*9+k))),"nontrivial closed interval");
  ++intervals;
 }
 return {q,order:m,triples,intervals,oddComponents:q+(q&1),alternate:true};
}
console.log({independent,admissible,instances:[2,3,4,5,6].map(test)});
