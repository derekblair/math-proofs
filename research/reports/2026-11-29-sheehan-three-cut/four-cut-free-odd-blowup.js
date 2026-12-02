"use strict";
const assert = require("node:assert/strict");

function petersen() {
  return Array.from({length: 5}, (_, i) => [
    [i, (i + 1) % 5], [i, i + 5], [i + 5, 5 + (i + 2) % 5],
  ]).flat();
}

function semiblowup(m) {
  const size = 2 * m;
  const pole = petersen().filter(edge => edge.every(v => v >= 2));
  const label = (i, v) => size + 8 * i + v - 2;
  const edges = Array.from({length: m}, (_, i) => [i, i + m]);
  const cycle = [];
  for (let i = 0; i < size; i++) {
    const next = (i + 1) % size;
    edges.push(...pole.map(edge => edge.map(v => label(i, v))));
    edges.push([i, label(i, 2)], [label(i, 5), label(next, 6)], [label(i, 4), next]);
    cycle.push(i, ...[2, 7, 5, 8, 6, 9, 4].map(v => label(i, v)));
  }
  return {order: 9 * size, edges, cycle};
}

function key(a, b) {
  return a < b ? a + "," + b : b + "," + a;
}

function neighbors(order, edges) {
  const adjacency = Array.from({length: order}, () => []);
  for (const [a, b] of edges) {
    assert.notEqual(a, b);
    assert(!adjacency[a].includes(b));
    adjacency[a].push(b);
    adjacency[b].push(a);
  }
  return adjacency;
}

function checkVertexCuts(adjacency, limit) {
  const n = adjacency.length;
  const marked = new Uint32Array(n);
  const removed = new Uint8Array(n);
  const queue = new Uint32Array(n);
  let cases = 0;
  function visit(next, depth) {
    const serial = ++cases;
    const start = removed.findIndex(flag => !flag);
    queue[0] = start;
    marked[start] = serial;
    let tail = 1;
    for (let head = 0; head < tail; head++) {
      for (const w of adjacency[queue[head]]) {
        if (removed[w] || marked[w] === serial) continue;
        marked[w] = serial;
        queue[tail++] = w;
      }
    }
    assert.equal(tail, n - depth);
    if (depth === limit) return;
    for (let j = next; j < n; j++) {
      removed[j] = 1;
      visit(j + 1, depth + 1);
      removed[j] = 0;
    }
  }
  visit(0, 0);
  return cases;
}

function verify(m) {
  const {order, edges, cycle} = semiblowup(m);
  const adjacency = neighbors(order, edges);
  assert(adjacency.every(row => row.length === 3));
  const ids = new Map(edges.map(([a, b], i) => [key(a, b), i]));
  const positions = new Map(cycle.map((v, i) => [v, i]));
  assert.equal(positions.size, cycle.length);
  const redBase = cycle.map((a, i) => ids.get(key(a, cycle[(i + 1) % cycle.length])));
  assert(redBase.every(Number.isInteger));
  const redSet = new Set(redBase);
  let chords = 0;
  const gaps = new Map();
  for (const [i, edge] of edges.entries()) {
    if (redSet.has(i)) continue;
    const covered = edge.filter(v => positions.has(v));
    assert(covered.length > 0);
    if (covered.length === 2) chords++;
    const gap = positions.get(covered[0]);
    assert(!gaps.has(gap));
    gaps.set(gap, i);
  }
  assert.equal(chords, 5 * m);
  const redLine = [];
  for (const [i, e] of redBase.entries()) {
    if (gaps.has(i)) redLine.push(gaps.get(i));
    redLine.push(e);
  }
  assert.equal(new Set(redLine).size, edges.length);
  const redLineEdges = new Set(redLine.map((u, i) => key(u, redLine[(i + 1) % redLine.length])));
  const lineEdges = [];
  for (let i = 0; i < edges.length; i++) {
    for (let j = i + 1; j < edges.length; j++) {
      if (edges[i].some(v => edges[j].includes(v))) lineEdges.push([i, j]);
    }
  }
  const line = neighbors(edges.length, lineEdges);
  assert(line.every(row => row.length === 4));
  assert([...redLineEdges].every(pair => {
    const [u, v] = pair.split(",").map(Number);
    return line[u].includes(v);
  }));
  const complement = neighbors(edges.length, lineEdges.filter(([u, v]) => !redLineEdges.has(key(u, v))));
  assert(complement.every(row => row.length === 2));
  const seen = new Set();
  const lengths = [];
  for (let i = 0; i < complement.length; i++) {
    if (seen.has(i)) continue;
    const stack = [i];
    seen.add(i);
    let count = 0;
    while (stack.length) {
      const u = stack.pop();
      count++;
      for (const v of complement[u]) {
        if (seen.has(v)) continue;
        seen.add(v);
        stack.push(v);
      }
    }
    lengths.push(count);
  }
  lengths.sort((a, b) => a - b);
  assert.deepEqual(lengths, [...Array(2 * m).fill(3), 21 * m]);
  const cubicCutChecks = checkVertexCuts(adjacency, 2);
  const lineCutChecks = checkVertexCuts(line, 3);
  console.log({m, cubicOrder: order, quarticOrder: edges.length, lengths, chords, cubicCutChecks, lineCutChecks});
}


function checkLocalColoringObstruction() {
  const inner = petersen().filter(e => e.every(v => v >= 2)).map(e=>e.map(v=>v-2));
  const ports = [2,3,0,4]; // [a1,a2,b1,b2] after removing two labels
  const stubs = list => list.map(v=>[v,-1]);
  function count(n, edges, onColor) {
    const occupied = Array(n).fill(0), color = Array(edges.length).fill(0);
    let total = 0;
    function walk(k) {
      if (k === edges.length) { onColor(color); ++total; return; }
      const [u,v]=edges[k];
      const avail=7 & ~(occupied[u] | (v < 0 ? 0 : occupied[v]));
      for (let t=1; t<=4; t*=2) if (t & avail) {
        color[k]=t; occupied[u]^=t; if (v>=0) occupied[v]^=t;
        walk(k+1); occupied[u]^=t; if (v>=0) occupied[v]^=t;
      }
    }
    walk(0);
    return total;
  }
  const c4=count(8,inner.concat(stubs(ports)),color=>{
    const [a1,a2,b1,b2]=color.slice(-4);
    assert.equal(a1,a2); assert.equal(b1,b2);
  });
  assert(c4>0);
  const right=inner.map(e=>e.map(v=>v+8));
  const j=[[ports[1],ports[3]+8],[ports[0],16],[ports[2]+8,16]];
  const p=[ports[2],ports[3],ports[0]+8,ports[1]+8,16];
  const c5=count(17,inner.concat(right,j,stubs(p)),()=>{});
  assert.equal(c5,0);
  console.log({fourPoleColorings:c4,fivePoleColorings:c5});
}
checkLocalColoringObstruction();

for (const m of [3, 4]) verify(m);
