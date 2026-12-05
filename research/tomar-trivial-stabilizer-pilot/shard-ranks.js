'use strict';
// Deterministic disjoint intervals for a later global attempt, not launched.
const N=3095136,S=Number(process.argv[2]||4096);
if(!Number.isSafeInteger(S)||S<=0||S>N)throw Error('bad shard size');
for(let start=0;start<N;start+=S)
 console.log(JSON.stringify({start,stop:Math.min(N,start+S)}));
