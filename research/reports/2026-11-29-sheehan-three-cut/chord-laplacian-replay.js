'use strict';

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function rankGF2(rows, columns) {
  const work = [...rows];
  let rank = 0;
  for (let col = 0; col < columns; col++) {
    const mask = 1 << col;
    let pivot = rank;
    while (pivot < work.length && !(work[pivot] & mask)) pivot++;
    if (pivot === work.length) continue;
    [work[pivot], work[rank]] = [work[rank], work[pivot]];
    for (let row = rank + 1; row < work.length; row++)
      if (work[row] & mask) work[row] ^= work[rank];
    rank++;
  }
  return rank;
}

function laplacian(chords) {
  const rows = chords.map(() => 0);
  const degrees = chords.map(() => 0);
  for (let i = 0; i < chords.length; i++) {
    const [a,b] = chords[i];
    for (let j = i+1; j < chords.length; j++) {
      const [c,d] = chords[j];
      if (a === c || a === d || b === c || b === d) continue;
      if ((a < c && c < b) === (a < d && d < b)) continue;
      rows[i] ^= (1 << i) | (1 << j);
      rows[j] ^= (1 << i) | (1 << j);
      degrees[i]++;
      degrees[j]++;
    }
  }
  return {rows, degrees};
}

function unionCycleCount(partner, phase) {
  const n = partner.length;
  let visited = 0;
  let cycles = 0;
  for (let vertex = 0; vertex < n; vertex++) {
    if (visited & (1 << vertex)) continue;
    const start = vertex;
    let current = start;
    cycles++;
    do {
      visited |= 1 << current;
      const adjacent = (current + phase) ^ 1;
      const step = (adjacent + n - phase) % n;
      visited |= 1 << step;
      current = partner[step];
    } while (current !== start);
  }
  return cycles;
}

function exhaustive(k) {
  const n = 2*k;
  const full = (1 << n) - 1;
  const partner = Array(n);
  const chords = Array(k);
  const summary = {k, diagrams:0, bothConnected:0};
  const small = new Map();
  function visit(used, count) {
    if (count === k) {
      const R = unionCycleCount(partner, 0);
      const T = unionCycleCount(partner, 1);
      const {rows, degrees} = laplacian(chords);
      const rank = rankGF2(rows, k);
      assert(k - rank + 1 === R + T, 'literal and algebraic component counts differ');
      const cofactor = rankGF2(rows.slice(0, -1), k-1) === k-1;
      assert(cofactor === (R === 1 && T === 1), 'literal and cofactor outcomes differ');
      summary.diagrams++;
      if (cofactor) summary.bothConnected++;
      if (k <= 4 && cofactor) {
        const type = [...degrees].sort().join(',');
        small.set(type, (small.get(type) ?? 0) + 1);
      }
      return;
    }
    const open = full ^ used;
    const a = open & -open;
    const i = 31 - Math.clz32(a);
    for (let candidates = open ^ a; candidates; candidates &= candidates - 1) {
      const b = candidates & -candidates;
      const j = 31 - Math.clz32(b);
      partner[i] = j;
      partner[j] = i;
      chords[count] = [i,j];
      visit(used | a | b, count + 1);
    }
  }
  visit(0,0);
  return k <= 4 ? {...summary, oddTreeDegreeProfiles: Object.fromEntries(small)} : summary;
}

function components(n, edges, active) {
  const adjacency = Array.from({length:n}, () => []);
  for (const [u,v] of edges) {
    adjacency[u].push(v);
    adjacency[v].push(u);
  }
  let visited = 0, count = 0;
  for (let u = 0; u < n; u++) {
    if (!(active & (1 << u)) || (visited & (1 << u))) continue;
    const stack = [u];
    visited |= 1 << u;
    count++;
    while (stack.length) {
      for (const v of adjacency[stack.pop()]) {
        if (visited & (1 << v)) continue;
        visited |= 1 << v;
        stack.push(v);
      }
    }
  }
  return count;
}

function paddedCofactor(blue,mask,root) {
  const n=blue.length, active=i=>!!(mask & (1<<i)), rows=blue.map((_,i)=>1<<i);
  for(let i=0;i<n;i++)if(i!==root&&active(i)){
    rows[i]=0;
    const [a,b]=blue[i];
    for(let j=0;j<n;j++)if(i!==j&&active(j)){
      const [c,d]=blue[j];
      if(a===c||a===d||b===c||b===d)continue;
      if((a<c&&c<b)===(a<d&&d<b))continue;
      rows[i]^=1<<i;
      if(j!==root)rows[i]^=1<<j;
    }
  }
  return rankGF2(rows,n)===n;
}

function checkFixture(aCycles, bCycles) {
  const n = 16, full = (1 << n) - 1;
  const endEdge = [n-1,0];
  const red = Array.from({length:n}, (_, i) => [i, (i+1)%n]);
  const blue = [];
  [aCycles,bCycles].forEach((cycles, side) => {
    for (const cycle of cycles) {
      for (let i=0; i<cycle.length; i++) {
        const a = 2*cycle[i]+side, b = 2*cycle[(i+1)%cycle.length]+side;
        blue.push(a < b ? [a,b] : [b,a]);
      }
    }
  });
  let legal = 0, paddedTests = 0;
  const results = {};
  for (let mask=1; mask<=full; mask++) {
    let endpoints = 0;
    const chosen = [];
    for (let each=mask; each; each&=each-1) {
      const edge = blue[31-Math.clz32(each & -each)];
      const occupied = (1 << edge[0]) | (1 << edge[1]);
      if (endpoints & occupied) { endpoints=0; break; }
      endpoints |= occupied;
      chosen.push(edge);
    }
    if (!endpoints) continue;
    const cuts = [];
    const retained = [];
    let open = endpoints;
    for (const [u,v] of red) {
      if (u !== endEdge[0] && (open & (1<<u)) && (open & (1<<v))) {
        open ^= (1<<u)|(1<<v);
        cuts.push([u,v]);
      } else {
        retained.push([u,v]);
      }
    }
    if (open) continue;
    legal++;
    const {rows} = laplacian(chosen);
    const nChords = chosen.length;
    const r = components(n, [...cuts, ...chosen], endpoints);
    const u = components(n, [...retained, ...chosen], full);
    assert(nChords - rankGF2(rows,nChords) + 1 === r + u, 'fixture nullity identity');
    const odd = rankGF2(rows.slice(0,-1),nChords-1) === nChords-1;
    assert(odd === (r === 1 && u === 1), 'fixture parity differs from literal BFS');
    for(let i=0;i<blue.length;i++) if(mask&(1<<i)) {
      assert(paddedCofactor(blue,mask,i)===odd,'padded cofactor disagrees');
      paddedTests++;
    }
    if (odd) {
      const phase = cuts.every(([i]) => i%2 === 0) ? 'even'
        : cuts.every(([i]) => i%2 === 1) ? 'odd' : 'mixed';
      const label = phase+'-'+nChords;
      results[label] = (results[label] ?? 0) + 1;
    }
  }
  return {legal, results, paddedTests};
}

const diagrams = Array.from({length:8}, (_, i) => exhaustive(i+1));
const fixtures = [
  checkFixture([[7,0,6],[5,2,3,1,4]], [[2,1,7,3,5,6,4,0]]),
  checkFixture([[7,5,4],[1,3,0,2,6]], [[2,4,3,6,0,7,1,5]])
];
console.log(JSON.stringify({diagrams, fixtures}));
