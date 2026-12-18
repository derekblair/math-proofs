"use strict";
const assert=require("node:assert/strict");
let seed=0x1433ca47;
const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
const sum=xs=>xs.reduce((x,y)=>x+y,0n);
const abs=x=>x<0n?-x:x;
const ev=(g,v)=> +(g.a.reduce((s,a,i)=>s+a*BigInt(v[i]),0n)>=g.b);
const pop=x=>x.reduce((s,t)=>s+t,0);
const bitvec=(n,x)=>Array.from({length:n},(_,i)=>(x>>i)&1);
function original(c,x){for(const layer of c)x=layer.map(g=>ev(g,x));return x[0];}
function first(g,n,k){
 const p=g.a.map(a=>2n*a);
 const c=1n-2n*g.b;
 return [...p,...Array(n).fill(0n),c,-sum(p)-c];
}
function later(g){
 const p=g.a.flatMap(a=>[a,-a]);
 const c=sum(g.a)-2n*g.b+1n;
 return [...p,c,-c];
}
function build(c,n,k,D){
 const raw=c.map((layer,l)=>{
   let gs=layer.slice();
   if(l+1<c.length) gs.push({a:Array(layer[0].a.length).fill(0n),b:0n});
   return gs.flatMap(g=>{
     const p=l===0?first(g,n,k):later(g);
     assert.equal(sum(p),0n);
     return l===c.length-1?[p]:[p,p.map(x=>-x)];
   });
 });
 const B=raw.flat().reduce((b,p)=>{let v=sum(p.map(abs));return b>v?b:v;},0n);
 const K=(D+1n)*(B+1n);
 return {K,pad:[...Array(n-k).fill(1),...Array(k).fill(0),1,0],
     layers:raw.map(l=>l.map(p=>{
       const a=p.map(x=>K+x),b=K*BigInt(p.length)/2n;
       assert.equal(2n*b,sum(a));
       assert(a.every(w=>w>0n&&D*abs(w-K)<K));
       return {a,b};
     }))};
}
let cases=0,assignments=0,gateChecks=0,layerChecks=0,ties=0;
for(let fixture=0;fixture<160;fixture++){
 const n=1+rnd(8),d=1+rnd(6),D=1n<<BigInt(10+rnd(183));
 let prev=n;
 const c=Array.from({length:d},(_,l)=>{
   const m=l===d-1?1:1+rnd(6),scale=fixture%4===0?(1n<<BigInt(70+rnd(73))):1n;
   let a=Array.from({length:m},()=>({a:Array.from({length:prev},()=>BigInt(rnd(13)-6)*scale+BigInt(rnd(3)-1)),b:BigInt(rnd(17)-8)*scale}));
   prev=m;return a;
 });
 let total=0,ref=0;
 for(let k=0;k<=n;k++){
   const mod=build(c,n,k,D);
   let got=0,above=0,center=0;cases++;
   for(let mask=0;mask<1<<n;mask++){
     const x=bitvec(n,mask),wt=pop(x),dir=Math.sign(wt-k);
     let v=[...x,...mod.pad],o=x.slice();
     for(let l=0;l<d;l++){
       o=c[l].map(g=>ev(g,o));
       const layer=mod.layers[l];
       v=layer.map(g=>{
         const s=g.a.reduce((s,a,i)=>s+a*BigInt(v[i]),0n);
         gateChecks++;
         if(s===g.b)ties++;
         assert.notEqual(s,g.b);
         return +(s>=g.b);
       });
       const expected=dir<0?Array(v.length).fill(0):dir>0?Array(v.length).fill(1):l===d-1?o:[...o.flatMap(y=>[y,1-y]),1,0];
       assert.deepEqual(v,expected);layerChecks++;
     }
     got+=v[0];above+=+(wt>k);center+=+(wt===k&&original(c,x));assignments++;
   }
   assert.equal(got-above,center);
   total+=center;
 }
 for(let mask=0;mask<1<<n;mask++)ref+=original(c,bitvec(n,mask));
 assert.equal(total,ref);
}
console.log(JSON.stringify({fixtures:160,cases,assignments,gateChecks,layerChecks,ties}));
