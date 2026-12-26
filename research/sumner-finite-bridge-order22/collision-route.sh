#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
{
sed '/^const \[tLo,tHi,a=0,m=1\]/,$d' width-scout.js
cat <<'JS'
const d=10,n=22,o=[];
for(const s of [-1,1])for(const z of [-1,1]){
 const A=Array.from({length:n},()=>[]);
 function arc(a,b){A[a].push([b,1]);A[b].push([a,-1]);}
 for(let w=1;w<n-1;w++)if(w<=d)arc(w,0);else arc(0,w);
 const stem=s===-1?1:d+1;
 if(z===-1)arc(n-1,stem);else arc(stem,n-1);
 if(census.maxOpposite(A)!==d)throw Error("wrong collision degree");
 const N=census.needsAwayFromCenter(A),c=census.minimumSpine(A,N,0);
 census.verifyCertificate(A,c,N);
 if(c.best>41||!c.path.includes(0))throw Error("tie collision not in direct route");
 o.push({s,z,bound:c.best,key:census.rootKey(A)});
}
console.log(JSON.stringify(o,null,2));
JS
} | node
