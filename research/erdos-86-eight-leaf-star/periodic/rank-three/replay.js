"use strict";

function weight(x) {
  let count = 0;
  for (; x; x &= x - 1) count++;
  return count;
}

const sign = n => n % 2 ? -1 : 1;
const canonical = (x, j) => sign(weight(x & ((1 << j) - 1)));

function quotient(basis) {
  const orbit = [0];
  for (const v of basis) orbit.push(...orbit.map(w => w ^ v));
  if (new Set(orbit).size !== 8) throw Error("expected independent basis");
  const rep = [], pos = [], mul = [], vertices = [];
  for (let x = 0; x < 256; x++) {
    const y = Math.min(...orbit.map(v => x ^ v));
    rep[x] = y;
    if (x === y) {
      pos[x] = vertices.length;
      vertices.push(x);
    }
    const mask = orbit.indexOf(x ^ y);
    let z = y, phase = 1;
    for (let i = 0; i < basis.length; i++) if (mask & (1 << i)) {
      for (let j = 0; j < 8; j++) if (z & (1 << j)) phase *= canonical(basis[i], j);
      z ^= basis[i];
    }
    mul[x] = phase;
  }
  const graph = vertices.map(x => Array.from({ length: 8 }, (_, j) => {
    const y = x ^ (1 << j);
    return [pos[rep[y]], canonical(x, j) * mul[y]];
  }));
  for (const [x, edges] of graph.entries()) {
    if (new Set(edges.map(([y]) => y)).size !== 8 || edges.some(([y]) => x === y)) {
      throw Error("expected loopless simple quotient");
    }
    const square = Array(32).fill(0);
    for (const [y, s] of edges) {
      if (!graph[y].some(([z, t]) => z === x && t === s)) throw Error("asymmetry");
      for (const [z, t] of graph[y]) square[z] += s * t;
    }
    if (square.some((s, y) => s !== (x === y ? 8 : 0))) throw Error("bad square matrix");
  }
  const lift = a => rep.map((y, x) => a[pos[y]] * mul[x]);
  return { graph, lift, vertices };
}

function cut(graph, vertices, mask) {
  const sides = [[], []];
  vertices.forEach((v, x) => sides[weight(v & mask) % 2].push(x));
  const left = sides[0];
  const right = [];
  const unseen = new Set(sides[1]);
  const blocks = [];
  for (const start of unseen) {
    const part = [start];
    unseen.delete(start);
    for (const x of part) for (const [y] of graph[x]) if (unseen.delete(y)) part.push(y);
    blocks.push(part);
    right.push(...part);
  }
  if (left.length !== 16 || right.length !== 16) throw Error("bad partition");
  const L = new Map(left.map((x, i) => [x, i]));
  const R = new Map(right.map((x, i) => [x, i]));
  const leftEdges = left.map(x => graph[x].filter(([y]) => L.has(y) && L.get(y) < L.get(x))
    .map(([y, s]) => [L.get(y), s]));
  const cross = left.map(x => graph[x].filter(([y]) => R.has(y)).map(([y, s]) => [R.get(y), s]));
  return { left, right, blocks, leftEdges, cross };
}

function optionsForBlock(graph, part) {
  const choices = [];
  for (let n = 0; n < 3 ** part.length; n++) {
    const spins = part.map((_, i) => Math.floor(n / 3 ** i) % 3 - 1);
    let holes = 0, base = 0, independent = true;
    for (const [i, x] of part.entries()) {
      if (!spins[i]) {
        holes |= 1 << i;
        base++;
      }
      for (const [y, s] of graph[x]) {
        const j = part.indexOf(y);
        if (j < 0 || j >= i) continue;
        if (!spins[i] && !spins[j]) independent = false;
        base += s * spins[i] * spins[j];
      }
    }
    if (independent) choices.push({ spins, holes, base });
  }
  return choices;
}

function maximize({ graph, vertices }, mask) {
  const { left, right, blocks, leftEdges, cross } = cut(graph, vertices, mask);
  const blockOptions = blocks.map(p => optionsForBlock(graph, p));
  const tableCache = new Map();
  const tables = blockOptions.map(choices => {
    if (choices[0].spins.length === 1) return null;
    const key = JSON.stringify(choices);
    if (tableCache.has(key)) return tableCache.get(key);
    const table = new Int8Array(13 ** 4 * 16);
    let cursor = 0;
    for (let d = -6; d <= 6; d++) for (let c = -6; c <= 6; c++) {
      for (let b = -6; b <= 6; b++) for (let a = -6; a <= 6; a++) {
        const free = new Int8Array(16).fill(-100);
        for (const { spins: s, holes, base } of choices) {
          const score = base + a*s[0] + b*s[1] + c*s[2] + d*s[3];
          if (score > free[holes]) free[holes] = score;
        }
        for (let bit = 1; bit < 16; bit <<= 1) for (let h = 0; h < 16; h++) {
          if ((h & bit) && free[h ^ bit] > free[h]) free[h] = free[h ^ bit];
        }
        for (const x of free) table[cursor++] = x;
      }
    }
    tableCache.set(key, table);
    return table;
  });
  const spins = new Int8Array(16), field = new Int8Array(16), blocksHole = new Int8Array(16);
  const allSingleton = blocks.length === 16;
  if (!allSingleton && (blocks.length !== 4 || blocks.some(p => p.length !== 4))) {
    throw Error("expected four squares");
  }
  let best = -100, witness = null, checked = 0;
  function visit(i, score, started) {
    if (i === 16) {
      checked++;
      if (allSingleton) {
        for (let j = 0; j < 16; j++) score += Math.max(Math.abs(field[j]), blocksHole[j] ? 0 : 1);
      } else {
        for (let b = 0; b < 4; b++) {
          const j = 4 * b;
          const code = (field[j]+6) + 13*((field[j+1]+6) + 13*((field[j+2]+6) + 13*(field[j+3]+6)));
          const allow = (blocksHole[j] ? 0 : 1) + (blocksHole[j+1] ? 0 : 2)
            + (blocksHole[j+2] ? 0 : 4) + (blocksHole[j+3] ? 0 : 8);
          score += tables[b][16 * code + allow];
        }
      }
      if (score <= best) return;
      best = score;
      witness = Array(32);
      left.forEach((x, j) => witness[x] = spins[j]);
      let j = 0;
      for (const [b, part] of blocks.entries()) {
        let bestLocal = -100, winner;
        for (const { spins: local, holes, base } of blockOptions[b]) {
          let score = base, ok = true;
          for (let t = 0; t < part.length; t++) {
            if (holes >> t & 1 && blocksHole[j + t]) ok = false;
            score += field[j + t] * local[t];
          }
          if (ok && score > bestLocal) {
            bestLocal = score;
            winner = local;
          }
        }
        part.forEach((x, t) => witness[x] = winner[t]);
        j += part.length;
      }
      return;
    }
    let innerField = 0, allowHole = true;
    for (const [j, s] of leftEdges[i]) {
      innerField += s * spins[j];
      if (!spins[j]) allowHole = false;
    }
    if (allowHole) {
      spins[i] = 0;
      for (const [j] of cross[i]) blocksHole[j]++;
      visit(i + 1, score + 1, started);
      for (const [j] of cross[i]) blocksHole[j]--;
    }
    spins[i] = 1;
    for (const [j, s] of cross[i]) field[j] += s;
    visit(i + 1, score + innerField, true);
    if (started) {
      spins[i] = -1;
      for (const [j, s] of cross[i]) field[j] -= 2 * s;
      visit(i + 1, score - innerField, true);
      for (const [j, s] of cross[i]) field[j] += s;
    } else {
      for (const [j, s] of cross[i]) field[j] -= s;
    }
  }
  visit(0, 0, false);
  let replay = 0;
  for (const [x, edges] of graph.entries()) {
    if (!witness[x]) replay++;
    for (const [y, s] of edges) if (y < x) {
      if (!witness[x] && !witness[y]) throw Error("adjacent witness holes");
      replay += witness[x] * witness[y] * s;
    }
  }
  if (replay !== best) throw Error("bad optimum witness");
  return { best, checked, witness };
}

function verifySigning(Q, basis, witness, expected) {
  const occupied = Q.lift(witness);
  const filler = Q.lift(Array(32).fill(1));
  const f = occupied.map((s, x) => s || filler[x]);
  const vertical = x => occupied[x] ? -1 : 1;
  function edge(x, j) {
    const a = x & 255;
    if (j === 8) return vertical(a);
    const b = a ^ (1 << j);
    const lower = canonical(a, j) * f[a] * f[b];
    return x < 256 ? lower : lower * vertical(a) * vertical(b);
  }
  let positive = 0, squares = 0;
  for (let x = 0; x < 512; x++) for (let j = 0; j < 9; j++) {
    const a = edge(x, j);
    if (a !== edge(x ^ (1 << j), j)) throw Error("endpoint disagreement");
    if (basis.some(v => edge(x ^ v, j) !== a)) throw Error("missing period");
    if (a === 1 && !(x & (1 << j))) positive++;
    for (let k = j + 1; k < 9; k++) if (!(x & ((1 << j) | (1 << k)))) {
      const face = [a, edge(x, k), edge(x ^ (1 << k), j), edge(x ^ (1 << j), k)];
      if (face.every(s => s === 1) || face.reduce((p, s) => p * s, 1) !== (k === 8 ? 1 : -1)) {
        throw Error("wrong square");
      }
      squares++;
    }
  }
  if (positive !== expected || squares !== 4608) throw Error("unexpected signing totals");
  return { positive, squares };
}

const cases = [
  { basis: [15, 51, 85], score: 42, checked: 21523361,
    witness: [0,1,-1,0,-1,0,1,1,1,1,1,-1,1,1,1,-1,1,-1,1,1,1,1,-1,-1,1,0,1,1,0,-1,-1,0] },
  { basis: [15, 51, 195], score: 42, checked: 21523361,
    witness: [0,-1,-1,0,1,1,1,-1,1,1,1,1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1,-1,-1,1,1,1,1,-1,-1] },
  { basis: [15, 51, 213], score: 43, checked: 4917248,
    witness: [0,1,1,1,-1,-1,1,1,1,-1,1,1,1,1,1,-1,1,1,-1,-1,1,0,1,-1,-1,-1,1,0,-1,-1,-1,1] },
];
for (const { basis, score, checked, witness } of cases) {
  const Q = quotient(basis);
  const verified = verifySigning(Q, basis, witness, 1024 + 8 * score);
  if (process.argv.includes("--witness-only")) {
    console.log({ basis, ...verified });
    continue;
  }
  const mask = Array.from({length: 255}, (_, i) => 255 - i)
    .find(x => weight(x) >= 6 && basis.every(v => weight(v & x) % 2 === 0));
  const result = maximize(Q, mask);
  if (result.best !== score || result.checked !== checked) throw Error("unexpected search result");
  verifySigning(Q, basis, result.witness, verified.positive);
  console.log({ basis, mask, quotientScore: result.best, states: result.checked, ...verified });
}
