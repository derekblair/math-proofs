"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(f,"utf8")),E={"T":[[0,1,-1],[1,2,-1],[0,3,-1],[1,4,-1],[2,5,-1],[3,4,0],[4,5,1]],"B1":[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,4,-1]],"B2":[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,8,-1],[4,8,-1]],"KT":[[0,1,-1],[0,2,-1],[2,1,0],[0,3,-1],[3,1,1]],"K":[[0,1,-1],[0,2,-1],[0,3,-1],[1,2,0],[1,3,1],[2,3,2]],"L":[[0,5,-1],[1,6,-1],[2,7,-1],[3,8,-1],[4,9,-1],[0,1,-1],[5,6,0],[1,2,-1],[6,7,1],[2,3,-1],[7,8,2],[3,4,-1],[8,9,3]]};
const sources=[
 ["K",3,read("../erdos-gyarfas-k4-elementary-three-abelian-kernel/atlas.json"),9],
 ["L",3,read("../erdos-gyarfas-all-class-two-covers/certificates.json"),3],
 [null,5,read("../erdos-gyarfas-elementary-five-abelian-kernel/local.json").filter(z=>z.name!=="L5"),4]
];
function exponents(name,q,W){
 const C=Array(1+Math.max(...E[name].map(x=>x[2]))).fill(0);
 for(let i=0;i<W.length;i++){
  const a=Math.floor(W[i]/q),b=Math.floor(W[(i+1)%W.length]/q);
  const e=E[name].find(([x,y])=>a===x&&b===y||b===x&&a===y);assert(e);
  if(e[2]>=0)C[e[2]]+=e[0]===a?1:-1;
 }return C;
}
let n=0;
for(const [name,p,rows,expected] of sources){
 let count=0;
 for(const z of rows){
  const rank=z.M?z.M.length:2;if(rank<2||!z.bar)continue;
  const a=exponents(name??z.name,p**rank,z.bar.x),b=exponents(name??z.name,p**rank,z.bar.y);
  assert(a.every((x,i)=>a.every((y,j)=>x*b[j]===y*b[i])));count++;
 }
 assert.equal(count,expected);n+=count;
}
console.log(JSON.stringify({compatibleRawExponentPairs:n,characteristicThree:12,characteristicFive:4}));

const replacement={"M":[[1,0,1,1],[0,1,0,0]],"bar":{"x":[8,12,32,37,17,13,33,28],"y":[10,14,34,39,19,15,35,30],"bridge":[8,4,24,21,1,5,25,31,34]}};
let k2=0;
for(const z of read("../erdos-gyarfas-elementary-two-abelian-kernel/atlas.json")){
 if(z.name!=="L"||z.M.length<2)continue;const rank=z.M.length,q=2**rank;
 const B=JSON.stringify(z.M)===JSON.stringify(replacement.M)?replacement.bar:z.bar;assert(B);
 const G=Array.from({length:10*q},()=>new Set());
 for(const [u,v,k]of E.L)for(let s=0;s<q;s++){
  let t=s;for(let i=0;i<rank;i++)if(k>=0&&z.M[i][k])t^=2**i;
  const x=u*q+s,y=v*q+t;G[x].add(y);G[y].add(x);
 }
 const {x,y,bridge}=B,all=[...x,...y,...bridge.slice(1,-1)],dy=d=>d>=4&&(d&(d-1))===0;
 assert(all.every(v=>Number.isInteger(v)&&v>=0&&v<10*q)&&new Set(all).size===all.length);
 for(const w of [x,y])assert(dy(w.length)&&w.every((z,i)=>G[z].has(w[(i+1)%w.length])));
 assert(x.includes(bridge[0])&&y.includes(bridge.at(-1))&&bridge.slice(1).every((w,i)=>G[bridge[i]].has(w)));
 assert(dy(2*(x.length+y.length)+4*(bridge.length-1)));
 const a=exponents("L",q,x),b=exponents("L",q,y);assert(a.every((x,i)=>a.every((y,j)=>x*b[j]===y*b[i])));k2++;
}
assert.equal(k2,51);console.log(JSON.stringify({characteristicTwoLadder:k2}));
