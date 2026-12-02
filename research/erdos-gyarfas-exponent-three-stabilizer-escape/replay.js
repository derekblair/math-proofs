"use strict";
const assert=require("node:assert/strict");
const mod=x=>(x%3+3)%3;
const V=Array.from({length:27},(_,i)=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)]);
const zero=[0,0,0], join=(a,b,k=1)=>a.map((x,i)=>mod(x+k*b[i]));
const wedge=(a,b)=>[[0,1],[0,2],[1,2]].map(([i,j])=>mod(a[i]*b[j]-a[j]*b[i]));
const W=(a,b)=>[a,b], mul=([a,r],[b,s])=>[join(a,b),join(join(r,s),wedge(a,b))];
const neg=a=>a.map(x=>mod(-x)), inverse=([a,r])=>[neg(a),neg(r)];
const key=([a,b])=>a.concat(b).join("");
const isZero=v=>v.every(x=>!x);
let pairs=0,stabilizers=0,controls=0;
for(const u of V)for(const v of V){
 const c=wedge(u,v);if(isZero(c))continue;pairs++;
 const H=new Set();
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let t=0;t<3;t++){
    H.add(key(W(join(join(zero,u,a),v,b),join(zero,c,t))));
 }
 assert.equal(H.size,27);
 for(const [a,b] of [[1,0],[1,1],[1,2],[0,1]])for(let shift=0;shift<3;shift++){
   const q=join(join(zero,u,a),v,b), g=W(q,join(zero,c,shift));
   const g2=mul(g,g);assert(H.has(key(g))&&H.has(key(g2)));stabilizers++;
   const withBadShift=V.filter(j=>{
     const x=W(j,zero), g1=mul(mul(inverse(x),g),x), g2=mul(g1,g1);
     controls++;
     assert.equal(H.has(key(g1)),H.has(key(g2)));
     return H.has(key(g1));
   });
   assert.equal(withBadShift.length,9);
 }
}
console.log(JSON.stringify({pairs,stabilizers,controls}));
