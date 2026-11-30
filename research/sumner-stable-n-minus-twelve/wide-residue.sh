#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export N12_LIMIT="${1:-8}"
{
sed '/^const \[tLo,tHi,a=0,m=1\]/,$d' width-scout.js
cat <<'JS'
const fs=require('fs');
const R=JSON.parse(fs.readFileSync(process.env.N12_INPUT||"RESIDUES.json","utf8"));
if(!R.length){console.log(JSON.stringify({adaptive:0,comparisons:0,residue:[]}));process.exit(0);}
const limit=Number(process.env.N12_LIMIT);
if(!Number.isInteger(limit)||limit<7||limit>9)throw Error('width limit 7..9');
const models=adaptive.modelSets(limit), hs=Array.from({length:limit-6},(_,j)=>j+7);
let count=0,comparisons=0;
const residue=[],cert=[];
for(const x of R){
 if(census.maxOpposite(x.A)!==11||census.rootKey(x.A)!==x.key)throw Error("corrupted residue literal");
 const r=adaptive.task(x,models,hs,43);
 if(r.h){count++;comparisons+=r.checked;cert.push(r);}
 else residue.push(x);
 console.error(JSON.stringify({key:x.key,h:r.h??0,L:r.L??null,patterns:r.checked??0}));
}
console.log(JSON.stringify({adaptive:count,comparisons,cert,residue},null,2));
JS
} | node
