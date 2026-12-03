const assert = require("node:assert/strict");
const word = [0,37,4,56,7,46,19,53,12,41,1,31,21,53,10,48,13,34,22,50,9,45,4,48,16,47,0,57,15,44,24,40,9,55,5,43,22,41,17,35,14,57,12,45,23,33,5,37,2,50,16,49,5,61,24,36,30,38,20,45,26,42,28,50,15,56,18,39,13,55,30,51,14,40,19,59,11,58,10,32,6,34,20,47,17,44,8,39,23,52,21,55,17,58,2,36,18,47,19,33,6,31,26,44,3,34,29,42,30,59,22,52,25,35,4,59,8,49,29,40,1,38,15,33,27,42,0,52,24,48,27,41,7,51,16,31,11,60,9,32,7,61,28,35,6,36,12,49,25,60,18,43,26,46,25,38,10,43,14,54,2,46,13,57,11,61,20,54,27,60,3,53,28,39,1,37,3,51,23,58,29,56,21,54,8,32];
const n = word.length;
const m = 62;
const first = [0, 10, 26, 135, 163, 174];
const second = [4, 18, 36, 48, 131, 160];

function pairKey(a, b) {
    return a < b ? a + "," + b : b + "," + a;
}
function pairSet(walk) {
    return new Set(walk.map((a, i) => pairKey(a, walk[(i + 1) % walk.length])));
}

const vectors = [];
for (let x = 0; x < 5; x++) {
    for (let y = 0; y < 5; y++) {
        for (let z = 0; z < 5; z++) {
            const v = [x, y, z];
            if (v.find(t => t !== 0) === 1) vectors.push(v);
        }
    }
}
assert.equal(vectors.length, 31);
const quotient = Array.from({ length: m }, () => []);
const positions = new Map();
for (let i = 0; i < n; i++) {
    const a = word[i];
    const b = word[(i + 1) % n];
    const key = pairKey(a, b);
    assert(!positions.has(key));
    positions.set(key, i);
    quotient[a].push(b);
    quotient[b].push(a);
}
assert.equal(n, 186);
for (let i = 0; i < 31; i++) {
    for (let j = 0; j < 31; j++) {
        const dot = vectors[i].reduce((sum, x, k) => sum + x * vectors[j][k], 0);
        assert.equal(positions.has(pairKey(i, j + 31)), dot % 5 === 0);
    }
}
for (let i = 0; i < m; i++) {
    assert.equal(quotient[i].length, 6);
    assert.equal(word.filter(v => v === i).length, 3);
    assert(quotient[i].every(j => (i < 31) !== (j < 31)));
}
function intersection(a, b) {
    const common = quotient[a].filter(j => quotient[b].includes(j));
    assert.equal(common.length, 1);
    return common[0];
}
const girthCycles = [];
for (let a = 0; a < 31; a++) {
    for (let b = a + 1; b < 31; b++) {
        for (let c = b + 1; c < 31; c++) {
            const ab = intersection(a, b);
            const bc = intersection(b, c);
            const ca = intersection(c, a);
            if (ab === bc) continue;
            const cycle = [a, ab, b, bc, c, ca];
            const cuts = cycle.map((v, i) =>
                positions.get(pairKey(v, cycle[(i + 1) % cycle.length])));
            girthCycles.push(cuts);
        }
    }
}
assert.equal(girthCycles.length, 3875);
const root = Array.from({ length: 2 * n }, (_, e) =>
    e < n ? [e, (e + 1) % n] : [e - n, n + word[e - n]]);
const original = Array.from({ length: n }, (_, i) => [i, n + (i + 1) % n]).flat();
const originalEdges = pairSet(original);
function rootAlternate(cuts) {
    const missing = new Set(cuts);
    if (cuts.some(i => missing.has((i + 1) % n))) return null;
    const adjacency = Array.from({ length: n + m }, () => []);
    for (let e = 0; e < 2 * n; e++) {
        const selected = e < n
            ? !missing.has(e)
            : missing.has(e - n) !== missing.has((e - n + n - 1) % n);
        if (!selected) continue;
        const [a, b] = root[e];
        adjacency[a].push([b, e]);
        adjacency[b].push([a, e]);
    }
    assert(adjacency.every(a => a.length === 0 || a.length === 2));
    const cycle = [];
    let last = -1;
    let current = 0;
    do {
        const [next, e] = adjacency[current].find(([neighbor]) => neighbor !== last);
        cycle.push(e);
        last = current;
        current = next;
    } while (current !== 0);
    return cycle.length === n + cuts.length ? cycle : null;
}
function checkLift(cycle, expectedDistance) {
    const selected = new Set(cycle);
    const insertions = new Map();
    for (let e = 0; e < 2 * n; e++) {
        if (selected.has(e)) continue;
        const v = Math.min(...root[e]);
        assert(!insertions.has(v));
        insertions.set(v, e);
    }
    const lineCycle = [];
    for (let i = 0; i < cycle.length; i++) {
        const a = cycle[i];
        const b = cycle[(i + 1) % cycle.length];
        const v = root[a].find(x => root[b].includes(x));
        assert.notEqual(v, undefined);
        lineCycle.push(a);
        if (insertions.has(v)) lineCycle.push(insertions.get(v));
    }
    assert.equal(lineCycle.length, 2 * n);
    assert.equal(new Set(lineCycle).size, 2 * n);
    assert(lineCycle.every((a, i) =>
        root[a].some(v => root[lineCycle[(i + 1) % lineCycle.length]].includes(v))));
    const newEdges = pairSet(lineCycle);
    assert.equal([...originalEdges].filter(e => !newEdges.has(e)).length, expectedDistance);
}
let witnesses = 0;
for (const cuts of girthCycles) {
    const cycle = rootAlternate(cuts);
    if (!cycle) continue;
    checkLift(cycle, 12);
    witnesses++;
}
assert.equal(witnesses, 373);
const seedCuts = new Set([...first, ...second]);
const seedFaces = [first, second].map(cuts =>
    new Set(cuts.flatMap(i => [word[i], word[(i + 1) % n]])));
assert(seedFaces.every(s => s.size === 6));
assert([...seedFaces[0]].every(v => !seedFaces[1].has(v)));
const seed = rootAlternate([...seedCuts]);
assert(seed);
checkLift(seed, 24);

// Try one sign assignment per shortest cycle. Give the cycle odd parity,
// then fix the two disjoint coordinates outside it.
for (const cuts of girthCycles) {
    const signs = new Set([cuts[0]]);
    const parity = (edges) => edges.reduce((p, e) => p ^ Number(signs.has(e)), 0);
    if (parity([...seedCuts]) !== 0) {
        signs.add([...seedCuts].find(e => !cuts.includes(e)));
    }
    const retained = seed.filter(e => e < n);
    if (parity(retained) !== 1) {
        signs.add(retained.find(e => !cuts.includes(e)));
    }
    assert(!signs.has(undefined));
    assert.equal(parity(cuts), 1);
    assert.equal(parity([...Array(n).keys()]), 1);
    assert.equal(parity(retained), 1);
}
console.log({ girthCycles: girthCycles.length, witnesses, seedLength: seed.length });
