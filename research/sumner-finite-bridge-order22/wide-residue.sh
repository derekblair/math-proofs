#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export N22_LIMIT="${1:-8}"
export N22_INPUT="${2:-RESIDUES.json}"
{
sed '/^const \[tLo,tHi,a=0,m=1\]/,$d' width-scout.js
cat <<'JS'
const fs=require('fs'), limit=Number(process.env.N22_LIMIT);
if(!Number.isInteger(limit)||limit<7||limit>9)throw Error("width limit 7..9");
let input=JSON.parse(fs.readFileSync(process.env.N22_INPUT,"utf8"));
const hs=Array.from({length:limit-6},(_,i)=>i+7);
function parse(w){
 let pos=0;const A=[];
 function v(p=-1,s=0){
  if(w[pos++]!=='(')throw Error('bad open');
  const u=A.length;A.push([]);
  if(p!==-1){A[u].push([p,-s]);A[p].push([u,s]);}
  while(['+','-'].includes(w[pos]))v(u,w[pos++]==='+'?1:-1);
  if(w[pos++]!==')')throw Error('bad close');
 }
 v();if(pos!==w.length)throw Error('incomplete literal');
 return A;
}
const R=input.map(({key,A,...rest})=>({key,A:A??parse(key),...rest}));
const atlas=adaptive.modelSets(limit);
const result=[],open=[];
for(const x of R){
 if(x.A.length!==22||census.maxOpposite(x.A)!==10||census.rootKey(x.A)!==x.key)throw Error('unexpected literal');
 const r=adaptive.task(x,atlas,hs,41);
 if(r.h)result.push({...r,R:41-r.h-r.L});
 else open.push(x);
 console.error(JSON.stringify({key:x.key,h:r.h??0,L:r.L??null,checked:r.checked??0}));
}
console.log(JSON.stringify({checked:result.reduce((a,b)=>a+b.checked,0),result,open},null,2));
JS
} | node
