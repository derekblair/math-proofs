"use strict";
const fs = require("fs");
const P10=JSON.parse(fs.readFileSync("profiles10.json","utf8"));
const P11=JSON.parse(fs.readFileSync("profiles11.json","utf8"));
if(P11.length!==72)throw Error("length-11 prerequisite");
const D=Array.from({length:27},(_,x)=>[0,x%3,Math.floor(x/3)%3,Math.floor(x/9)]);
const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
function sig([support,weights],shifts){
 return pairs.map(([i,j])=>{
  const h=[0,0,0];
  for(let k=0;k<support.length;k++){
   const d=D[support[k]];
   h[(d[j]-d[i]+shifts[j]-shifts[i]+6)%3]+=weights[k];
  }
  return h;
 });
}
const shift0=D[0], m10=new Map();
let orbits10=0;
for(const [i,p] of P10.entries()) for(const [j,s] of D.entries()){
 const hs=sig(p,s), key=hs.slice(0,3).join(",");
 if(!m10.has(key))m10.set(key,[]);
 m10.get(key).push({i,j,hs});orbits10++;
}
let pairs11=0, rowsCompatible=0, bucketProbes=0, candidates=0, survivors=0;
const tail11=P11.flatMap((p,i)=>D.map((s,j)=>({i,j,hs:sig(p,s)})));
const deficit=h=>h.every(x=>x===10||x===11)&&h.reduce((a,b)=>a+b)===32;
function h0options(a,b){
 const result=[];
 for(let u=0;u<3;u++){
  const h=a.map((x,i)=>11-Number(i===u)-x-b[i]);
  if(h.some(x=>x<0))continue;
  if(deficit(h.map((x,v)=>x+a[(v+1)%3]+b[(v+2)%3]))) result.push(h);
 }
 return result;
}
const keep=[], unpeeled=[];
let triplesRemoved=0, tripleTests=0;
function expand([support,weights],shift,t){
 return support.flatMap((k,i)=>Array.from({length:weights[i]},()=>{
  return [t,...D[k].slice(1).map((x,j)=>(x+shift[j+1])%3)];
 }));
}
function neutral3(rows){
 for(let x=0;x<rows.length-2;x++) for(let y=x+1;y<rows.length-1;y++) for(let z=y+1;z<rows.length;z++){
  ++tripleTests;
  let good1=true,good2=true;
  for(let j=0;j<4;j++){
   const u=1<<((3-rows[x][j])%3);
   if(good1&&(u|(1<<((4-rows[y][j])%3))|(1<<((5-rows[z][j])%3)))!==7)good1=false;
   if(good2&&(u|(1<<((5-rows[y][j])%3))|(1<<((4-rows[z][j])%3)))!==7)good2=false;
   if(!good1&&!good2)break;
  }
  if(good1||good2)return true;
 }
 return false;
}
for(const [i,p] of P11.entries()){
 const h1=sig(p,shift0);
 for(const {i:j,j:k,hs:h2} of tail11){
  ++pairs11;
  const opts=h1.slice(0,3).map((h,r)=>h0options(h,h2[r]));
  if(opts.some(a=>!a.length))continue;
  ++rowsCompatible;
  for(const a of opts[0])for(const b of opts[1])for(const c of opts[2]){
   ++bucketProbes;
   for(const {i:l,j:m,hs:h0} of m10.get([a,b,c].join(","))??[]){
    ++candidates;
    if(h0.slice(3).every((h,r)=>deficit(h.map((x,u)=>x+h1[r+3][u]+h2[r+3][u])))){
     if(keep.length<25)keep.push([l,m,i,j,k]);
     survivors++;
     const rows=[...expand(P10[l],D[m],0),...expand(P11[i],D[0],1),...expand(P11[j],D[k],2)];
     if(neutral3(rows))triplesRemoved++;
     else unpeeled.push([l,m,i,j,k]);
    }
   }
  }
 }
}
console.log({length:32,profiles10:P10.length,orbits10,keys10:m10.size,pairs11,rowsCompatible,bucketProbes,candidates,survivors,triplesRemoved,tripleTests,tripleFree:unpeeled.length,keep:unpeeled.slice(0,5)});

fs.writeFileSync("no-cross-triple.json",JSON.stringify(unpeeled)+"\n");
