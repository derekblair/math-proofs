"use strict";
const { strict: assert } = require("node:assert");
const common = [[0,1],[2,3]];
const leftOnly = [[4,5],[0,4],[1,4],[2,5],[3,5]];
const rightOnly = [[6,7],[0,6],[1,6],[2,7],[3,7]];
function perfectMatchings(vertices, edges) {
  if (!vertices.length) return 1;
  const [first,...tail] = vertices;
  const neighbors = new Set(edges.flatMap(([u,v]) => u===first ? [v] : v===first ? [u] : []));
  return tail.filter(u=>neighbors.has(u)).reduce((s,u)=>s+perfectMatchings(tail.filter(v=>v!==u),edges),0);
}
const left = [...common,...leftOnly], right = [...common,...rightOnly], union = [...left,...rightOnly];
const x = Array.from({length:8},(_,i)=>i);
const result = [perfectMatchings([0,1,2,3,4,5],left), perfectMatchings([0,1,2,3,6,7],right),perfectMatchings(x,union)];
assert.deepEqual(result.slice(0,2),[1,1]);assert(result[2]>1);
const normalized = new Set(union.map(([u,v])=>Math.min(u,v)+","+Math.max(u,v)));
for(const [u,v] of [[1,6],[7,3],[2,5],[4,0]])assert(normalized.has(Math.min(u,v)+","+Math.max(u,v)));
console.log(JSON.stringify({leftPerfectMatchings:result[0],rightPerfectMatchings:result[1],unionPerfectMatchings:result[2]}));
