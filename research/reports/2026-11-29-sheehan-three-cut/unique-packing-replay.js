"use strict";
const assert=require("node:assert/strict");
function cyc(a){return a.map((x,i)=>[x,a[(i+1)%a.length]]);}
function eid(a,b,n){return Math.min(a,b)*n+Math.max(a,b);}
function fam(s){const n=4*s+4,F=Array.from({length:2*s},(_,i)=>[i,4*s-i]);
 return {n,blue:[[0,4*s,2*s],F.filter((e,i)=>i>0&&i%2===0).flat().concat(4*s+2),[4*s-1,1,2*s+1,2*s-1].concat(F.filter((e,i)=>i%2===1&&i!==1&&i!==2*s-1).flat(),4*s+1,4*s+3)].flatMap(cyc)};}
function earAtoms(n,blue){
 const b=new Set(blue.map(e=>eid(...e,n))),atoms=[];
 for(let i=0;i<n-1;i++)for(let j=i+2;j<n-1;j++){
  const es=i%2===j%2?[[i,j],[i+1,j+1]]:[[i,j+1],[i+1,j]];
  if(es.every(e=>b.has(eid(...e,n))))atoms.push({i,j,es,mask:(1n<<BigInt(i))|(1n<<BigInt(i+1))|(1n<<BigInt(j))|(1n<<BigInt(j+1)),passes:i%2===j%2});
 }
 return atoms;
}
function cross([a,b],[c,d]){const lo=Math.min(a,b),hi=Math.max(a,b);return ((lo<c&&c<hi)!==(lo<d&&d<hi));}
function outcome(at){return at.some(x=>x.passes)||at.some((x,i)=>at.slice(i+1).some(y=>x.es.some(e=>y.es.some(f=>cross(e,f)))));}
function packs(n,blue){
 const atoms=earAtoms(n,blue);let best=0,num=0,bad=0,good=0,firstGood=null;
 function rec(i,mask,a){
  if(a.length>best){best=a.length;num=bad=good=0;firstGood=null;}
  if(a.length===best){num++;if(outcome(a)){good++;if(!firstGood)firstGood=a.map(x=>[x.i,x.j]);}else bad++;}
  for(let j=i;j<atoms.length;j++)if(!(mask&atoms[j].mask))rec(j+1,mask|atoms[j].mask,[...a,atoms[j]]);
 }
 rec(0,0n,[]);
 return {num,best,bad,good,firstGood,atoms:atoms.length};
}

let classCases=0,brute=0;
for(let s=3;s<=128;s++){
 const {n,blue}=fam(s),p=2*s,q=4*s;
 const a=earAtoms(n,blue);
 for(const A of a){
  const i=A.i,j=A.j;
  const D=i===0&&j===p,E=i===p+2&&j===q+1;
  const normal=i>=0&&i<=p-2&&j>=p+1&&j<=q-1&&Math.abs(i+j-q)<=1;
  assert.equal(D||E||normal,true);
  if(normal&&j+1===q)assert.equal(i===0,true);
  if(normal&&(j===q-1||j+1===q-1))assert.equal(i<=1,true);
  classCases++;
 }
 if(s<=12){
  const out=packs(n,blue);
  assert.equal(out.num,1);assert.equal(out.good,0);assert.equal(out.best,s);brute++;
 }
}
const alt=[ [0,2,6], [10,8,4], [5,7,11,1,9,3] ].flatMap(cyc);
const one=packs(12,alt);
assert.equal(one.num,1);assert.equal(one.best,2);assert.equal(one.good,0);
assert.equal(earAtoms(12,alt).some(x=>x.passes),true);
console.log(JSON.stringify({classCases,brute,n12:one}));
