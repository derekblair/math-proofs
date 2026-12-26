"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const I=n=>Array.from({length:n},(_,i)=>i),pop=x=>{let a=0;for(;x;x&=x-1)a++;return a;};
const pos=(n,m)=>I(n).filter(i=>m>>i&1);
const charts=Object.fromEntries([8,9,10,11,12].map(f=>[f,JSON.parse(fs.readFileSync(f===12?"HIGHBASE-12.log":"SIEVE-"+f+".log","utf8"))]));
const out=[];
function parts(A,max=4){if(!A)return [[]];return I(Math.min(A,max)).flatMap(i=>parts(A-i-1,i+1).map(P=>[i+1,...P]));}
function analyze(A,excess){
 const n=excess.length, f=excess.map(x=>x+8);
 assert(n<=7);
 const T=f.map(d=>charts[d].types.filter(x=>x.maxThreshold==="inf"||x.maxThreshold>A-2*(d-8)).map(x=>{
  const ty=x.adj.map(pop);return {adj:x.adj,ty,high:ty.filter(x=>x===4).length,low:ty.filter(x=>x===2).length};
 }).filter(t=>t.high<n));
 if(T.some(t=>!t.length))return {A,excess,reject:"no chart with high-degree cap",hMasks:0,signed:0,compatible:0,survivors:0};
 const allowed=T.map(t=>new Set(t.map(x=>x.high)));
 const P=I(n).flatMap(i=>I(n).filter(j=>i<j).map(j=>[i,j]));
 const H=I(n).map(()=>0),F=I(n).map(()=>0),L=I(n).map(()=>0),M=I(n).map(()=>0),cache=new Map();
 const inK4=(a,b)=>{const X=F[a]&F[b];return pos(n,X).some(u=>F[u]&X);};
 const stat={A,excess,hMasks:0,signed:0,compatible:0,survivors:0,first:null};
 function minlow(u){
  const h=pop(H[u]), neigh=pos(n,F[u]).sort((a,b)=>{
   const type=v=>(H[u]>>v&1)?4:(L[u]>>v&1)?2:3;
   return type(b)-type(a)||pop(F[b]&F[u])-pop(F[a]&F[u])||a-b;
  }), targ=neigh.map(v=>(H[u]>>v&1)?4:(L[u]>>v&1)?2:3), req=neigh.map(i=>neigh.map(j=>F[i]>>j&1));
  const key=f[u]+":"+targ.join("")+":"+req.flat().join("");
  if(cache.has(key))return cache.get(key);
  let min=Infinity;
  for(const t of T[u]){
   if(t.high!==h||t.low>=min)continue;
   const im=[];
   function map(k,used){
    if(k===neigh.length)return true;
    for(let v=0;v<t.adj.length;v++)if(!(used>>v&1)&&t.ty[v]===targ[k]&&im.every((w,j)=>(t.adj[v]>>w&1)===req[k][j])){
     im.push(v);if(map(k+1,used|1<<v))return true;im.pop();
    }
    return false;
   }
   if(map(0,0))min=t.low;
  }
  cache.set(key,min);return min;
 }
 function sign(Q,i,hcount,lcount){
  if(i===Q.length){
   stat.signed++;
   let low=0;
   for(const u of I(n)){
    const mu=minlow(u);if(!Number.isFinite(mu))return;low+=mu;
   }
   stat.compatible++;
   const Lmin=low-lcount;
   if(Lmin>hcount)return;
   // Some integer L in [Lmin,H] has H-L divisible by 3, since H itself is allowed.
   assert.equal(A,12);assert.deepEqual(excess,[2,2,2,2,2,2]);
   assert.equal(hcount,9);assert.deepEqual(F,H);assert(lcount===0);
   const opposite=H[0],side=((1<<n)-1)^opposite;
   assert(pop(opposite)===3&&pop(side)===3&&I(n).every(i=>H[i]===((side>>i&1)?opposite:side)));
   stat.survivors++;if(!stat.first)stat.first={H:[...H],F:[...F],L:[...L],M:[...M],hcount,Lmin};
   return;
  }
  const [u,v]=Q[i],x=1<<u,y=1<<v;
  sign(Q,i+1,hcount,lcount);
  F[u]^=y;F[v]^=x;
  if(!inK4(u,v)){
    L[u]^=y;L[v]^=x;
    if(pop(F[u]&F[v])<=2)sign(Q,i+1,hcount,lcount+1);
    L[u]^=y;L[v]^=x;
    M[u]^=y;M[v]^=x;
    if(pop(F[u]&F[v])<=3)sign(Q,i+1,hcount,lcount);
    M[u]^=y;M[v]^=x;
  }
  F[u]^=y;F[v]^=x;
 }
 for(let m=0;m<2**P.length;m++){
  H.fill(0);F.fill(0);L.fill(0);M.fill(0);
  const Q=[];
  for(let k=0;k<P.length;k++){const [u,v]=P[k];if(m>>k&1){H[u]|=1<<v;H[v]|=1<<u;}else Q.push([u,v]);}
  if(!H.every((h,i)=>allowed[i].has(pop(h))))continue;
  H.forEach((h,i)=>F[i]=h);
  if(P.some(([i,j])=>(F[i]>>j&1)&&inK4(i,j)))continue;
  stat.hMasks++;sign(Q,0,pop(m),0);
 }
 return stat;
}
const max=Math.max(...[9,10,11,12].map(f=>{assert.equal(typeof charts[f].max,"number");return charts[f].max+2*(f-8);}));
for(let A=12;A<max;A+=2){
 // At A>=12 only exceptional vertices can touch a high edge.
 assert(charts[8].types.every(x=>!x.adj.some(y=>pop(y)===4)||x.maxThreshold<=A));
 for(const e of parts(A)){
  if(e.includes(1)&&charts[9].max<=A-2)continue;
  if(e.some(x=>charts[8+x].max<=A-2*x))continue;
  const s=analyze(A,e);out.push(s);console.log(JSON.stringify(s));
 }
}
console.log(JSON.stringify({cap:max,totalProfiles:out.length,surviving:out.filter(x=>x.survivors).length}));
