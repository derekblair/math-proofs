"use strict";
const ck=(b,s)=>{if(!b)throw Error(s);};
const rng=n=>Array.from({length:n},(_,i)=>i),cyc=a=>a.map((v,i)=>[v,a[(i+1)%a.length]]), ky=(u,v)=>Math.min(u,v)+","+Math.max(u,v);
const F=[[13,6,3,1,4],[9,14,2,10,16],[19,5,8,0,7],[15,17,12,18,11]],n=20,V=rng(n),C=cyc(V),B=F.flatMap(cyc),mask=a=>a.reduce((t,v)=>t|1<<v,0);
const adj=(m,E)=>{let A=rng(m).map(()=>[]);for(let [u,v] of E){A[u].push(v);A[v].push(u);}return A;};
const size=(A,v=0,skip=[])=>{let seen=new Set([v]);for(let u of seen)for(let w of A[u])if(!skip.includes(w))seen.add(w);return seen.size;};
const R=adj(n,C).map(mask),P=adj(n,B),PB=P.map(mask);
let independent=0,guards=0;
for(let f=1;f<1<<n;f++){let r=0,b=0;for(let i=0;i<n;i++)if(f>>i&1){r|=R[i];b|=PB[i];}if(f&r)continue;independent++;if(!(r&~b))guards++;}
ck(independent===15126&&guards===0,"weak domination");
function* matches(f){
 if(f===0){yield [];return;}
 const j=31-Math.clz32(f&-f);
 for(let i of P[j])if(f>>i&1)for(let Y of matches(f^(1<<j)^(1<<i)))yield [[j,i],...Y];
}
let intervals=0;
for(let i of V)for(let l=2;l<=n;l+=2){
 const s=mask(rng(l).map(k=>(k+i)%n));
 ck(matches(s).next().done,"interval with perfect matching");intervals++;
}
let sol, probes=0;
function search(i,T,rm){
 if(i===n){
  if(!T)return false;
  probes++;
  const red=C.filter((_,i)=>!(rm>>i&1));
  for(let D of matches(T))if(size(adj(n,red.concat(D)))===n){sol={T,rm,D};return true;}
  return false;
 }
 if(search(i+1,T,rm))return true;
 const F=mask(C[i]);return !(T&F)&&search(i+1,T|F,rm|1<<i);
}
ck(search(0,0,0),"missing simple-switch witness");
const H=V.flatMap(i=>[i,n+i]), blueV=cyc(V.map(i=>i+n)),G=cyc(H).concat(B,blueV),A=adj(2*n,G),pre=i=>(i+n-1)%n;
const rm=C.filter((_,i)=>sol.rm>>i&1),fixed=V.map(i=>[i,n+i]),rr=V.filter(i=>!(sol.T>>i&1)).map(i=>[i,n+pre(i)]);
const SX=fixed.concat(rr,sol.D,rm.map(([i,j])=>[n+pre(i),n+pre(j)]));
const full=new Set(G.map(x=>ky(...x)));
ck(full.size===4*n&&A.every(x=>x.length===4),"not simple quartic");
ck(SX.every(e=>full.has(ky(...e)))&&adj(2*n,SX).every(x=>x.length===2)&&size(adj(2*n,SX))===2*n,"failed fixed-matching lift");
let triple=0,cuts=0;const W=rng(2*n),cc=F.concat([V.map(i=>i+n)]);
for(let a of W)for(let b of W)if(b>a)for(let c of W)if(c>b){
 const x=[a,b,c];ck(size(A,W.find(i=>!x.includes(i)),x)===2*n-3,"vertex cut");triple++;
}
function cut(S){return G.filter(([a,b])=>S.has(a)!==S.has(b)).length;}
for(let i of W)for(let l=2;l<=2*n-2;l++){ck(cut(new Set(rng(l).map(k=>H[(i+k)%(2*n)])))>4,"red-only interval cut");cuts++;}
for(let z=1;z<(1<<cc.length)-1;z++){ck(cut(new Set(cc.flatMap((a,i)=>z>>i&1?a:[])))>4,"blue-free cut");cuts++;}
const sparse=[0,4,3,2,1,9,8,7,5,6],k5=cyc(rng(5)).flatMap(([u,v])=>[[2*u,2*u+1],[2*u+1,2*v],[2*u+1,2*v+1],[2*u,2*((u+2)%5)]]);
ck(new Set(sparse).size===10&&cyc(sparse).every(e=>k5.some(f=>ky(...f)===ky(...e))),"failed genuine quartic support barrier");
const blueOnly=cyc(sparse).filter(([a,b])=>a%2===0&&b%2===0).map(([a,b])=>ky(a/2,b/2)).sort();
ck(blueOnly.join(";")==="0,2;0,3","wrong exact support");
console.log({independent,intervals,probes,blue:sol.D,redDeleted:rm,triple,cuts,sparseBlueSupport:blueOnly});
