#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base="${1:-n12-replay-input.js}"
{
sed '/^const \[tLo,tHi,a=0,m=1\]/,$d' "$base" | sed '/^for(let n=2;n<=11;n++){/,/^}/d;s/A.length>11/A.length>12/'
cat <<'JS'
function windmill(q,pTail=false){
  const n=q.reduce((a,b)=>a+b,0)+q.length+2+Number(pTail);
  const A=Array.from({length:n},()=>[]);
  const r=q.length;
  const arc=(u,v)=>{A[u].push([v,1]);A[v].push([u,-1]);};
  let x=r+1;
  for(let c=0;c<r;c++){arc(r,c);for(let j=0;j<q[c];j++)arc(x++,c);}
  arc(0,x++);
  if(pTail)arc(x++,r);
  if(x!==n)throw Error('windmill order');
  return A;
}
function add(A,v,dir){
  const B=A.map(x=>x.slice());
  B.push([[v,-dir]]);
  B[v].push([B.length-1,dir]);
  return B;
}
const W=windmill([10,2,2,3]);
const stem=add(W,0,-1), seen=new Map();
for(let v=0;v<stem.length;v++)for(const s of [-1,1]){
 const A=add(stem,v,s);
 if(census.maxOpposite(A)!==12)continue;
 seen.set(census.rootKey(A),A);
}
const models=adaptive.modelSets(6);
const lows=[],residue=[];
let direct=0;
for(const [key,A] of seen){
 const need=census.needsAwayFromCenter(A), p=census.minimumSpine(A,need,0);
 census.verifyCertificate(A,p,need);
 if(p.best<=47){direct++;continue;}
 const r=adaptive.task({A,key},models,[3,4,5,6],47);
 if(r.h)lows.push({key,...r});else residue.push({A,key,p:p.best});
}
const known=new Map();
for(let a=1;a<=8;a++) for(let b=a;b<=8;b++)for(let c=b;c<=8;c++){
 if(a+b+c===8)known.set(census.rootKey(windmill([11,a,b,c])),{demands:[11,a,b,c],pTail:false});
 if(a+b+c===7)known.set(census.rootKey(windmill([11,a,b,c],true)),{demands:[11,a,b,c],pTail:true});
}
const wides=[],open=[];
if(residue.length){
 const M=adaptive.modelSets(8);
 for(const x of residue){
  const r=adaptive.task(x,M,[7,8],47);
  const hall=known.get(x.key)??null;
  if(r.h)wides.push({...r,hall});else open.push({...x,hall});
 }
}
console.log(JSON.stringify({literalPerturbations:seen.size,direct,shallow:lows,shallowMisses:residue.length,wides,open},null,2));
JS
} | node
