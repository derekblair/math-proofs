"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
let s=fs.readFileSync(process.argv[2],"utf8");
const roster='[[8,0],[9,0],[10,-2],[11,-2],[12,-4]]';
const marker='const L=compact(A,F);retain(B,L,t);';
assert.equal(s.split(roster).length,2);assert.equal(s.split(marker).length,2);
s=s.replace(roster,'[[8,10]]').replace(marker,marker+
 'const hs=pos(F).filter(v=>pop(A[v])===4);'+
 'if(hs.length)console.log("RICH",JSON.stringify({n,X,ambient:a,F,L,highSlots:hs,threshold:t,extraAmbient:a.some((x,i)=>x!==A[i]),ambientHighSlotDegrees:hs.map(h=>pop(a[h]))}));');
process.stdout.write(s);
