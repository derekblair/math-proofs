"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const rows=fs.readFileSync(process.argv[2]??"RICH.log","utf8").split("\n").filter(l=>l.startsWith("RICH ")).map(l=>JSON.parse(l.slice(5)));
const slots=(L,M)=>L.flatMap((_,i)=>M>>i&1?[i]:[]);
const bonus=[0,0,3,6,12,18,25,32,43,54];
assert.equal(rows.length,3);
const result=[];
for(const row of rows){
 const G=row.L,d=G.map(a=>slots(G,a).length),w=[];
 assert(row.n===8&&row.X===0&&row.F===255&&!row.extraAmbient&&row.threshold===11);
 assert.deepEqual(row.ambient.slice(0,8),G);
 assert.deepEqual(row.ambient.slice(8),[0,0,0,0]);
 const highs=d.reduce((m,v,i)=>v===4?m|1<<i:m,0);
 assert.equal(highs,192);
 const common=G[6]&G[7];assert.equal(common,12);
 for(let J=0;J<256;J++){
  const K=slots(G,J);if(K.length!==4||K.some(i=>G[i]&J))continue;
  const U=slots(G,255^J),e=U.reduce((s,i)=>s+slots(G,G[i]&(255^J)).length,0)/2;
  const H0=19-2*e,B=K.reduce((s,i)=>s+bonus[d[i]],0);
  const h=K.reduce((s,i)=>s+d[i],0);
  const wins=extra=>{const H=Math.max(H0+extra,h);return 17*23+7*H+B>33*Math.floor((1166-7*23-H)/2)-15794;};
  assert(!wins(0));
  if(wins(1))w.push({J,H0,B,h});
 }
 assert.equal(w.reduce((m,x)=>m|x.J,0),255^highs);
 assert.equal(w.reduce((m,x)=>m&x.J,255),common);
 result.push({chart:G,highs,common,tight:w});
}
console.log(JSON.stringify(result));
