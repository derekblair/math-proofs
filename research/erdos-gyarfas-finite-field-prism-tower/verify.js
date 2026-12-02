"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const E=[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]];
const mon=(d)=>Array.from({length:d},(_,k)=>Array.from({length:2**(k+1)},(_,j)=>j.toString(2).padStart(k+1,"0").replaceAll("0","x").replaceAll("1","y"))).flat();
assert.deepEqual(data.map(x=>x.p),[2,3,5,7]);
for(const {p,scale,arms,seeds} of data){
 const mod=x=>(x%p+p)%p, id=()=>new Map([["",1]]);
 const range=(P,d)=>mon(d).map(k=>P.get(k)||0);
 const state=(v,P,d)=>v+"|"+range(P,d).join(",");
 function step(P,a,b,d){
   const e=E.find(([u,v])=>u===a&&v===b||u===b&&v===a);
   assert(e);
   const g=e[2]*(e[0]===a?1:-1), X=Math.abs(g)===1?"x":"y",Q=new Map();
   for(const [u,k] of P)for(let j=0;j<=Math.min(g===0?0:g>0?1:d,d-u.length);j++){
      const v=u+X.repeat(j), c=g<0&&j%2?-1:1;
      Q.set(v,mod((Q.get(v)||0)+c*k));
   }
   return new Map([...Q].filter(([u,k])=>k!==0));
 }
 assert.equal(arms.length,3);assert((scale&(scale-1))===0);
 const interior=new Set(),endpoints=[],tail=[];
 arms.forEach((W,i)=>{
   assert.equal(W[0],1);assert.equal(W.at(-1),1);
   assert.equal(W.length-1,scale*(i?3:1));let P=id();
   for(let j=0;j<W.length;j++){
     const key=state(W[j],P,2);
     if(j===0||j===W.length-1)endpoints.push(key);
     else {assert(!interior.has(key));interior.add(key);}
     if(j+1<W.length)P=step(P,W[j],W[j+1],3);
   }
   tail.push(range(P,3).slice(6));
 });
 assert(endpoints[0]!==endpoints[1]);
 endpoints.forEach((x,i)=>{assert.equal(x,endpoints[i%2]);assert(!interior.has(x));});
 const d1=tail[1].map((v,i)=>mod(v-tail[0][i])),d2=tail[2].map((v,i)=>mod(v-tail[0][i]));
 let minor=null;for(let i=0;i<d1.length;i++)for(let j=i+1;j<d1.length;j++){
   const determinant=mod(d1[i]*d2[j]-d1[j]*d2[i]);if(!minor&&determinant)minor=[i,j,determinant];
 }
 assert(minor);
 assert.equal(seeds.length,2);
 seeds.forEach((W,i)=>{
    const degree=i+1,L=W.length;
    assert(L>=4&&(L&(L-1))===0);
    let P=id();const seen=new Set();
    for(let z=0;z<L;z++){
      const key=state(W[z],P,degree);assert(!seen.has(key));seen.add(key);
      P=step(P,W[z],W[(z+1)%L],degree);
    }
    assert(range(P,degree).every(x=>x===0));
 });
 console.log(JSON.stringify({p,scale,vertices:interior.size+2,minor,seeds:seeds.map(x=>x.length)}));
}
