#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
{
sed '/^console.log(JSON.stringify(replay(),null,2));/d' sumner-stable-n-minus-eleven-replay.js
cat <<'JS'
const A=Array.from({length:21},()=>[]);
function arc(u,v){A[u].push([v,1]);A[v].push([u,-1]);}
let leaf=5;
for(let c=0;c<4;c++){
  arc(4,c);
  for(let j=0;j<(c===0?9:2);j++)arc(leaf++,c);
}
arc(0,20);
const key=census.rootKey(A);
if(leaf!==20||census.maxOpposite(A)!==10||
 key!== "(+()-()-()-()-()-()-()-()-()-()-(+(-()-())+(-()-())+(-()-())))")
 throw Error('terminal literal mismatch');
const found=adaptive.task({A,key},adaptive.modelSets(8),[8],39);
if(found.h!==8||found.L!==26||found.checked!==25096)throw Error('width-eight join');
console.log(JSON.stringify(found));
JS
} | node
