// Run with Node.js.
const result = (function () {
"use strict";
const assert=require("node:assert/strict");
let seed=271536;
function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
function tournament(size,mode){
 const g=Array.from({length:size},()=>new Uint8Array(size));
 const arc=(i,j)=>{g[i][j]=1;};
 if(mode==="reselect"){
  const b=(size-2)/2,k=(b-1)/2;
  assert(b%2===1);
  arc(0,1);
  for(let i=0;i<b;i++){
   const c=2+i,d=2+b+i;
   arc(c,0);arc(c,1);arc(0,d);arc(1,d);
   for(let j=1;j<=k;j++){
    arc(c,2+(i+j)%b);arc(d,2+b+(i+j)%b);
   }
   for(let j=0;j<b;j++){
    const e=2+b+j;
    if(((j-i+b)%b)<k)arc(c,e);else arc(e,c);
   }
  }
 }else for(let i=0;i<size;i++)for(let j=i+1;j<size;j++){
  const forward=mode===0?rand()<.5:mode===1?rand()<.67:((j-i)%(size+1)<=(size>>1));
  arc(forward?i:j,forward?j:i);
 }
 return g;
}
const counters={upper:0,lower:0,reselected:0,placements:0};
function check(g,x,y,extras,centerLeaf){
 const a=2+extras.length,W=extras.reduce((s,e)=>s+e.leaves.length,0)+centerLeaf[0].length+centerLeaf[1].length;
 const n=a+2+x+y+W;
 assert(g.length===2*n-2 && W<=2*Math.min(x,y)-a+1);
 const V=Array.from({length:g.length},(_,i)=>i);
 const out=g.map(row=>row.reduce((p,q)=>p+q,0)),inn=out.map(s=>g.length-1-s);
 const Dp=Math.max(...out),Dr=Math.max(...inn);
 if(Dp>=Math.max(n-1,2*(n-y-1)-2)||Dr>=Math.max(n-1,2*(n-x-1)-2)){
  counters.upper++;return;
 }
 counters.lower++;
 const P=V.filter(v=>out[v]===Dp),R=V.filter(v=>inn[v]===Dr);
 let p=P[0],r=R[0];
 assert(p!==r);
 for(let i=0;i<2;i++)for(let j=0;j<2;j++){
  p=P[0];r=R[0];
  let c,d;
  const S=V.filter(v=>v!==r&&g[p][v]),T=V.filter(v=>v!==p&&g[v][r]);
  if(i===j){
   let h=S.find(v=>T.includes(v));
   if(h===undefined){
    assert(Dp===n-1&&Dr===n-1);
    assert(P.length===n-1&&R.length===n-1);
    const q=P.find(v=>R.some(w=>g[w][v]));
    assert(q!==undefined);
    p=q;r=R.find(w=>g[w][p]);
    h=V.find(v=>g[p][v]&&g[v][r]);
    counters.reselected++;
   }
   assert(h!==undefined);
   const k=V.find(v=>v!==p&&v!==r&&v!==h&&(i===0?g[h][v]:g[v][h]));
   assert(k!==undefined);
   [c,d]=i===0?[h,k]:[k,h];
  }else{
   const C=i===0?S:T,D=i===0?T:S;
   c=C.find(v=>D.some(w=>g[v][w]));
   assert(c!==undefined);
   d=D.find(w=>g[c][w]);
  }
  const centers=[c,d],used=new Set([p,r,c,d]);
  assert(used.size===4&&g[c][d]&&g[p][centers[i]]&&g[centers[j]][r]);
  const jobs=[];
  for(const e of extras){
   const h=centers[e.center];
   const w=V.find(v=>!used.has(v)&&(e.enter?g[v][h]:g[h][v]));
   assert(w!==undefined);used.add(w);
   for(const sign of e.leaves)jobs.push([w,sign]);
  }
  for(let role=0;role<2;role++)for(const sign of centerLeaf[role])jobs.push([centers[role],sign]);
  for(let s=0;s<y;s++)jobs.push([p,1]);
  for(let s=0;s<x;s++)jobs.push([r,0]);
  for(const [root,sign] of jobs){
   const w=V.find(v=>!used.has(v)&&(sign?g[root][v]:g[v][root]));
   assert(w!==undefined);used.add(w);
  }
  assert(used.size===n);counters.placements++;
 }
}
for(let trial=0;trial<4000;trial++){
 const a=2+Math.floor(rand()*7),x=a+2+Math.floor(rand()*6),y=a+2+Math.floor(rand()*6);
 const extras=[];
 for(let i=2;i<a;i++)extras.push({center:Math.floor(2*rand()),enter:rand()<.5,leaves:Array.from({length:1+Math.floor(2*rand())},()=>Number(rand()<.5))});
 const c=[[],[]],W=extras.reduce((s,e)=>s+e.leaves.length,0);
 const size=2*(a+2+x+y+W)-2;
 check(tournament(size,trial%3),x,y,extras,c);
}
const f=[{center:0,enter:true,leaves:[0]},{center:1,enter:false,leaves:[0,1]}];
check(tournament(32,"reselect"),4,4,f,[[],[]]);
assert(counters.reselected>=2);
console.log(JSON.stringify(counters));

})();
console.log(JSON.stringify(result));
