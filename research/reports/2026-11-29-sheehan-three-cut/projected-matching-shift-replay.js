"use strict";
const assert = require("node:assert/strict");
const range = n => Array.from({length:n},(_,i)=>i);
const ring = xs => xs.map((x,i)=>[x,xs[(i+1)%xs.length]]);
const key = ([u,v]) => [u,v].sort((a,b)=>a-b).join(",");
function connected(edges, vertices) {
  const adj = new Map(vertices.map(v=>[v,[]]));
  for (const [u,v] of edges) { adj.get(u).push(v); adj.get(v).push(u); }
  if (![...adj.values()].every(es=>es.length===2)) return false;
  const visit = new Set([vertices[0]]), queue = [vertices[0]];
  for (const v of queue) for (const u of adj.get(v))
    if (!visit.has(u)) { visit.add(u); queue.push(u); }
  return visit.size===vertices.length;
}
function scan(acy, bcy, orientation) {
  const vertices=range(16);
  const red=ring(vertices);
  const blueA=acy.flatMap(c=>ring(c.map(i=>2*i)));
  const blueB=ring(bcy.map(i=>2*i+1));
  const blue=blueA.concat(blueB);
  assert.equal(new Set(red.concat(blue).map(key)).size,32);
  const phaseBits=[0x55,0xaa], counts={first:0,on4:0,on6:0,both:0,phaseFirst:[0,0],phaseBoth:[0,0]};
  for(let mask=1; mask<(1<<16); ++mask) {
    const add=blue.filter((_,i)=>((mask>>i)&1)===1);
    const support=add.flat();
    const active=new Set(support);
    if(active.size!==support.length) continue;
    const rem=red.filter((e,i)=>i%2===orientation && e.every(v=>active.has(v)));
    if(2*rem.length!==active.size || rem.some(e=>key(e)==="0,15")) continue;
    if(!connected(rem.concat(add),[...active])) continue;
    counts.first++;
    if(rem.length===4) counts.on4++;
    if(rem.length===6) counts.on6++;
    const bbits=mask>>>8;
    const kept=new Set(rem.map(key));
    const win=connected(red.filter(e=>!kept.has(key(e))).concat(add),vertices);
    for (let p=0;p<2;++p) if((bbits&phaseBits[p])===bbits) {
      counts.phaseFirst[p]++;
      if(win) counts.phaseBoth[p]++;
    }
    if(win) counts.both++;
  }
  return counts;
}
const fixed = scan([[7,0,6],[5,2,3,1,4]],[2,1,7,3,5,6,4,0],0);
assert.deepEqual(fixed.phaseFirst,[4,4]);
assert.deepEqual(fixed.phaseBoth,[0,0]);
assert.equal(fixed.both,3);
const acy=[[7,5,4],[1,3,0,2,6]], bcy=[2,4,3,6,0,7,1,5];
const auto = scan(acy,bcy,0), other=scan(acy,bcy,1);
assert.deepEqual([auto.first,auto.on4,auto.on6,auto.both],[17,5,12,0]);
assert.equal(other.both,3);
console.log({fixed,auto,other});
