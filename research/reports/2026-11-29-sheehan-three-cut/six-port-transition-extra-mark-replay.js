'use strict';
// Exact six-port replay: selected crossing + preserve or exclude any one marked edge.
const L=[0,1,2],R=[3,4,5],all=L.concat(R),F=63;
function match(a){return a.length===0?[[]]:a.slice(1).flatMap((j)=>match(a.filter(t=>t!==a[0]&&t!==j)).map(m=>[[a[0],j],...m]));}
function connected(p,q){
 if(!p.length)return true;
 let vis=new Set([p[0][0]]);
 for(let i=0;i<6;++i)for(const [u,v] of p.concat(q))if(vis.has(u)||vis.has(v)){vis.add(u);vis.add(v);}
 return vis.size===2*p.length;
}
const caps=[0,1,2].map(k=>L.map(i=>[i,3+(i+k)%3])), check=(x,msg)=>{if(!x)throw Error(msg);};
const bit=(m,i)=>m>>i&1;
function go(m,p,q,mk,avoid){
 let wt=0,ct=0, supported=0;const cnt=L.filter(i=>bit(m,i)).length;
 const mark=mk<0?mk+2:bit(m,mk); // -2,-1 exterior marked edge on side 0 or 1
 for(const cap of caps){
  if(cap.some(([i,j])=>bit(m,i)!==bit(m,j)))continue;
  if(!connected(p,cap.filter(([i])=>bit(m,i)))||!connected(q,cap.filter(([i])=>!bit(m,i))))continue;
  const markFromCap=mk<0?mark:bit(m,cap.find(e=>e.includes(mk))[0]);check(markFromCap===mark,'mark color');
  const w=cap.reduce((a,[i])=>a^(bit(m,i)===mark?1:0),Number(avoid));
  wt^=w; ++ct;
  if(w&&cnt!==0&&cnt!==3){
   const minority=cnt===1?1:0;
   check(mark===(avoid?minority^1:minority),'wrong mark on splice');
   const M=minority?p:q, C=cap.filter(([i])=>bit(m,i)===minority);
   check(M.length===1&&C.length===1&&C[0][0]<3&&C[0][1]>=3,'red crossing splice');
   ++supported;
  }
 }
 if(cnt===0||cnt===3)check(wt===0,'mono total cancels');
 else check(ct<=1&&wt===supported,'unique mixed');
 return wt;
}
let states=0,marks=0;
for(let m=1;m<=F;m+=2){
 let T=all.filter(i=>bit(m,i)),U=all.filter(i=>!bit(m,i));
 for(const p of match(T))for(const q of match(U)){
  ++states;
  for(const mk of [-2,-1,...all])for(const avoid of [false,true]){go(m,p,q,mk,avoid);++marks;}
 }
}
for(const f of [-1,0,3])check(go(9,[[0,3]],[[1,2],[4,5]],f,false)===1,'retain plant');
for(const g of [-2,1,2,4,5])check(go(9,[[0,3]],[[1,2],[4,5]],g,true)===1,'avoid plant');
console.log({states,marks,plantCases:8});
