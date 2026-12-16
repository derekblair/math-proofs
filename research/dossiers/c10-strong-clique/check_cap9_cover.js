"use strict";
function check() {
const vertices = [0, 1, 2, 3, 4, 5];
const pairs = [];
for (const x of vertices) for (const y of vertices) if (x < y) pairs.push([x, y]);
const key = Array.from({length: 6}, () => Array(6));
for (const [i, [x, y]] of pairs.entries()) key[x][y] = key[y][x] = i;
function pop(mask) {
  let n = 0;
  while (mask) { mask &= mask-1; n++; }
  return n;
}
const cycles = [];
function walk(path, used) {
  if (path.length >= 3 && path[1] < path.at(-1)) {
    const e = path.map((x, i) => key[x][path[(i+1)%path.length]]);
    cycles.push({e, mask: e.reduce((m, i) => m | (1<<i), 0)});
  }
  for (const x of vertices) {
    if (x > path[0] && !(used & (1<<x))) walk([...path, x], used | (1<<x));
  }
}
for (const x of vertices) walk([x], 1<<x);

function distinctPossible(sizes) {
  const bins = Array(10).fill(0);
  for (const x of sizes) bins[Math.max(0,x)]++;
  let seen = 0;
  for (let i=0; i<sizes.length; i++) {
    seen += bins[i];
    if (seen > i) return false;
  }
  return true;
}

function paths(g) {
  const templates = [];
  function choose(edges, i, left, chosen) {
    if (i===edges.length) {
      if (left===0) templates.push(chosen.slice());
      return;
    }
    const e=edges[i];
    if (g & (1<<e)) {
      if (left>=1) choose(edges, i+1, left-1, chosen);
      return;
    }
    for (const length of [2, 3, 5, 7]) {
      if (length > left) continue;
      chosen.push([e, length]);
      choose(edges, i+1, left-length, chosen);
      chosen.pop();
    }
  }
  for (const {e} of cycles) choose(e, 0, 10, []);
  return templates;
}

function certificate(templates, trueDegrees, lo, hi) {
  for (const modes of templates) {
    const sizes=[];
    for (const [e, len] of modes) {
      if (len===2) sizes.push(lo[e]);
      else {
        const [x,y] = pairs[e];
        for (let p=0; p<(len-1)/2; p++) {
          sizes.push(trueDegrees[x]-hi[e], trueDegrees[y]-hi[e]);
        }
      }
    }
    if (distinctPossible(sizes)) return {modes, sizes};
  }
}

function coverSplit(g, degree, t, lo) {
  const choices=paths(g), trueDegrees=t.map(x=>9-x);
  const hi=pairs.map(([x,y]) => 9-Math.max(degree[x],degree[y]));
  for (const [e,[x,y]] of pairs.entries()) {
    if (g & (1<<e)) continue;
    for (let q=lo[e]; q<hi[e]; q++) {
      const lowUpper=hi.slice(), highLower=lo.slice();
      lowUpper[e]=q;
      highLower[e]=q+1;
      const low=certificate(choices,trueDegrees,lo,lowUpper);
      if (!low) continue;
      const high=certificate(choices,trueDegrees,highLower,hi);
      if (high) return {g,t,split:[x,y,q],low,high};
    }
  }
}

const witnesses=[];
let total=0, five=0, six=0, splits=0;
for (let g=0; g<1<<15; g++) {
  const m=pop(g);
  if (m>8) continue;
  const c5=cycles.filter(c=>c.e.length===5 && !(g&c.mask)).map(c=>c.e);
  const c6=cycles.filter(c=>c.e.length===6 && pop(g&c.mask)===2)
    .map(c=>c.e.filter(e=>!(g&(1<<e))));
  const degree=Array(6).fill(0), t=Array(6).fill(0);
  for (const [e,[x,y]] of pairs.entries()) if (g&(1<<e)) { degree[x]++; degree[y]++; }
  function row(i,left) {
    if (i===6) {
      total++;
      const lo=pairs.map(([x,y])=>Math.max(0, 6-Math.max(t[x],t[y])));
      if (c5.some(e=>distinctPossible(e.map(j=>lo[j])))) { five++; return; }
      if (c6.some(e=>distinctPossible(e.map(j=>lo[j])))) { six++; return; }
      const proof=coverSplit(g,degree,t.slice(),lo);
      if (!proof) throw new Error(JSON.stringify({g,t}));
      splits++;
      witnesses.push(proof);
      return;
    }
    for (let r=0; r<=Math.min(left, 9-degree[i]); r++) {
      t[i]=degree[i]+r;
      row(i+1,left-r);
    }
  }
  row(0,8-m);
}
if (total!==1066495 || splits!==3315) throw new Error("Unexpected census");
return {total,five,six,splits,witnesses};
}
const {total,five,six,splits} = check();
if (five !== 710542 || six !== 352638) throw new Error("Incorrect route census");
console.log(JSON.stringify({total,five,six,splits}));
