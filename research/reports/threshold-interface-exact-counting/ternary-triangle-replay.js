"use strict";
const assert = require("node:assert/strict");
let seed=0x55a961dd;
function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>10)%n;}
function put(base,extra){return base.map((x,i)=>extra[i]===null?x:extra[i]);}
function blank(n){return Array(n).fill(null);}
function encode(row,d){return row.reduce((x,a,i)=>x+a*d**i,0);}
function tuples(lists){let a=[[]];for(const l of lists)a=a.flatMap(v=>l.map(x=>[...v,x]));return a;}
let tests=0,boxes=0,checked=0,padded=0;
for(let t=0;t<225;t++){
 const d=t%11===0?3:2,m=d===3?3:3+t%5;
 const group=Array.from({length:m},(_,i)=>(i+t)%3); // 0: fixed y, 1: fixed x, 2: fixed z
 const rel=Array.from({length:m},(_,i)=>{
  if(t%4===1)return [[0,0,0],[1,0,1],[0,1,1]];
  const v=[];
  for(let x=0;x<d;x++)for(let y=0;y<d;y++){
   if(t%4===0) v.push([x,y,random(d)]);
   else for(let z=0;z<d;z++)if(random(4)<(t%4===2?1:2))v.push([x,y,z]);
  }
  return v.length?v:[[0,0,0]];
 });
 const vals=Array.from({length:3},()=>Array.from({length:d**m},()=>BigInt(random(23)-11)*(1n<<BigInt(t%75))));
 const w=(axis,row)=>vals[axis][encode(row,d)];
 const direct=Array(d**m).fill(0n);
 let volume=0;
 function brute(i,x,y,z){
  if(i===m){volume++;if(w(0,x)+w(1,y)+w(2,z)<0n)direct[encode(z,d)]++;return;}
  for(const r of rel[i])brute(i+1,[...x,r[0]],[...y,r[1]],[...z,r[2]]);
 }
 brute(0,[],[],[]);
 const fixedAxis=[1,0,2],I=rel.map((R,i)=>[...new Set(R.map(v=>v[fixedAxis[group[i]]]))]);
 const result=Array(d**m).fill(0n);let used=0;
 for(const fixed of tuples(I)){
  const domains=[[],[],[]].map((_,type)=>tuples(rel.map((R,i)=>group[i]===type?R.filter(v=>v[fixedAxis[type]]===fixed[i]):[null])));
  const as=domains[0],bs=domains[1],ks=domains[2];
  const on=(seq,axis)=>seq.map(v=>v===null?null:v[axis]);
  const fixedX=blank(m),fixedY=blank(m),fixedZ=blank(m);
  for(let i=0;i<m;i++)(group[i]===0?fixedY:group[i]===1?fixedX:fixedZ)[i]=fixed[i];
  const x=(a,k)=>put(put(fixedX,on(a,0)),on(k,0));
  const y=(k,b)=>put(put(fixedY,on(k,1)),on(b,1));
  const z=(a,b)=>put(put(fixedZ,on(a,2)),on(b,2));
  const A=as.map(a=>ks.map(k=>w(0,x(a,k))));
  const B=ks.map(k=>bs.map(b=>w(1,y(k,b))));
  const C=as.map(a=>bs.map(b=>w(2,z(a,b))));
  const step=Math.min(as.length,bs.length,ks.length);
  const P=3n*(11n<<BigInt(t%75))+1n;
  for(let i=0;i<as.length;i+=step)for(let j=0;j<bs.length;j+=step)for(let k=0;k<ks.length;k+=step){
   const L=(l,r)=>A[l]?.[r]??P,R=(l,r)=>B[l]?.[r]??P,Z=(l,r)=>C[l]?.[r]??P;
   for(let a=i;a<i+step;a++)for(let b=j;b<j+step;b++)for(let c=k;c<k+step;c++){
    const actual=a<as.length&&b<bs.length&&c<ks.length,pass=L(a,c)+R(c,b)+Z(a,b)<0n;
    if(!actual){assert.equal(pass,false);padded++;continue;}
    used++;if(pass)result[encode(z(as[a],bs[b]),d)]++;
   }
   boxes++;
  }
 }
 assert.equal(used,volume);assert.deepEqual(direct,result);checked+=used;tests++;
}
console.log(JSON.stringify({tests,boxes,checked,padded}));
