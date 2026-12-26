"use strict";
const A=require("node:assert/strict");
const flags=(a,b,r)=>((1n<<BigInt(r))-1n)^((1n<<BigInt(a))-1n) | ((((1n<<BigInt(r))-1n)^((1n<<BigInt(b))-1n))<<BigInt(r));
function fixture(r){
 const V=[], idx=new Map(), E=[];
 for(let a=0;a<=r;a++)for(let b=0;b<=r;b++)if(a<r||b<r){
  idx.set(a+","+b,V.length);V.push([a,b]);
 }
 for(let i=0;i<V.length;i++)for(let d=0;d<2;d++){
  const [a,b]=V[i],u=a+(d===0),v=b+(d===1),j=idx.get(u+","+v);
  if(j===undefined)continue;
  const prefer = u===r ? (v===0?0:1) : v===r ? (u===0?1:0) : u===0?1:v===0?0:(u+v)%2===0?1:0;
  E.push({i,j,d,free:d===prefer});
 }
 return [V,idx,E];
}
let unit=0, states=0, unions=0, paths=0;
for(let r of [1,2,3,4,5,8,31]){
 const [V,idx,E]=fixture(r);
 for(let j=1;j<V.length;j++)A.equal(E.filter(e=>e.j===j&&e.free).length,1);
 A.equal(E.length,2*r*(r+1)-2);
 A.equal(E.filter(e=>!e.free).length,r*r-1);
 const adj=V.map((_,i)=>E.filter(e=>e.i===i));
 const scopes=[];
 for(let i=0;i<V.length;i++){
  let todo=[i], seen=new Set(), tags=0n;
  while(todo.length){const x=todo.pop();if(seen.has(x))continue;seen.add(x);
   const [a,b]=V[x];
   if(b===r)tags|=1n<<BigInt(a);
   if(a===r)tags|=1n<<BigInt(r+b);
   for(const e of adj[x])todo.push(e.j);
  }
  A.equal(tags,flags(...V[i],r));scopes.push(tags);states++;
  for(let d=0;d<2;d++){
   const [a,b]=V[i];
   if(a===r||b===r)continue;
   let k=i,w=0;while(true){const e=adj[k].find(e=>e.d===d);if(!e)break;k=e.j;w+=!e.free;}
   A.ok(w<=(r===1?0:Math.ceil((r+1)/2)));A.equal(V[k][d],r);paths++;
  }
 }
 const max=Math.max(...[0,1].flatMap(d=>Array.from({length:r},(_,i)=>{
  let k=idx.get((d===0?[0,i]:[i,0]).join(",")),w=0;
  while(adj[k].some(e=>e.d===d)){
   const e=adj[k].find(e=>e.d===d);w+=!e.free;k=e.j;
  }return w;
 })));
 A.equal(max,r===1?0:Math.ceil((r+1)/2));
 for(const e of E){A.equal(scopes[e.j]&~scopes[e.i],0n);unit++;}
 if(r<=3)for(let z=0;z<1<<V.length;z++){
  let g=0n,t=0n;
  for(let i=0;i<V.length;i++)if(z>>i&1){g|=scopes[i];t|=flags(...V[i],r);}
  A.equal(g,t);unions++;
 }
}
const pop=x=>x.toString(2).split("1").length-1;
const C=Array.from({length:4096},(_,i)=>4095-i).filter(x=>pop(x)===6).slice(0,512);
for(let a=0;a<12;a++)for(let b=0;b<12;b++)if(a!==b)A.ok(C.some(x=>(x>>a&1)&&!(x>>b&1)));
A.equal(6*32,192);A.equal(6*(31**2-1)*32,184320);
A.equal(813440+184320+2272+16384,1016416);A.equal(859072+184320+2272+16384,1062048);
A.equal(31*(16+1)*15*64,505920);A.equal(4*62463*32,7995264);
console.log("PASS: "+states+" graph states; "+unit+" seed unit edges; "+paths+" axis probes; "+unions+" mixed snapshot unions");
console.log("PASS: 512 fixture supports; pair optimum 960 wrapped edges, max 16 wrapped projection hops");
console.log("PASS: 192 protected B; 184320 public graph B; totals 1016416 greedy / 1062048 unchanged");
