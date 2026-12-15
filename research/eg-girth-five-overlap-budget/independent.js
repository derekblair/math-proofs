"use strict";
const assert = require("node:assert/strict");
const fixed = [0,1,2,3,4,5];
const pair = (x,y) => [x,y].sort((a,b)=>a-b).join(",");
const edges = q => q.map((x,i)=>pair(x,q[(i+1)%6]));
const wedges = q => q.map((x,i)=>x+":"+pair(q[(i+5)%6],q[(i+1)%6]));
let rows=0, valid=0, bad=0;
const counts={3:0,4:0,8:0};
function visit(q) {
  if (q.length<6) {
    for (const x of [...fixed,6+q.length]) visit([...q,x]);
    return;
  }
  rows++;
  if (new Set(q).size!==6 || new Set([...wedges(fixed),...wedges(q)]).size!==12) return;
  const fixedEdges=edges(fixed), newEdges=edges(q);
  const adj=Array.from({length:12},()=>new Set());
  for (const p of new Set([...fixedEdges,...newEdges])) {
    const [u,v]=p.split(",").map(Number);
    adj[u].add(v);adj[v].add(u);
  }
  if (adj.some(s=>s.size>3)) return;
  valid++;
  const overlap=q.filter(x=>x<6);
  if (overlap.length<2) return;
  if (overlap.length===2 &&
      fixedEdges.includes(pair(...overlap)) && newEdges.includes(pair(...overlap))) return;
  bad++;
  function dfs(s,v,path,left) {
    if (left===1) return adj[v].has(s);
    return [...adj[v]].some(x=>x>s && !path.includes(x) && dfs(s,x,[...path,x],left-1));
  }
  const length=[3,4,8].find(d=>adj.some((_,s)=>dfs(s,s,[s],d)));
  assert.ok(length,JSON.stringify(q));
  counts[length]++;
}
visit([]);
assert.deepEqual({rows,valid,bad,counts},{rows:117649,valid:745,bad:672,counts:{3:360,4:276,8:36}});
console.log(JSON.stringify({rows,valid,bad,counts}));
