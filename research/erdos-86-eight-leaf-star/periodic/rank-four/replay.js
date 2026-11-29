"use strict";

const weight = x => {
  let count = 0;
  for (; x; x &= x - 1) count++;
  return count;
};
const sign = n => n % 2 ? -1 : 1;
const canonical = (x, j) => sign(weight(x & ((1 << j) - 1)));

function quotient(dim, basis) {
  const orbit = [0];
  for (const v of basis) orbit.push(...orbit.map(w => w ^ v));
  const representative = [], side = [[], []], slot = [], multiplier = [];
  for (let x = 0; x < 1 << dim; x++) {
    const y = Math.min(...orbit.map(v => x ^ v));
    representative[x] = y;
    if (x === y) {
      const parity = weight(x) % 2;
      slot[y] = side[parity].length;
      side[parity].push(y);
    }
    const mask = orbit.indexOf(x ^ y);
    let z = y, phase = 1;
    for (let i = 0; i < basis.length; i++) if (mask & (1 << i)) {
      for (let j = 0; j < dim; j++) if (z & (1 << j)) {
        phase *= canonical(basis[i], j);
      }
      z ^= basis[i];
    }
    multiplier[x] = phase;
  }
  const matrix = side[1].map(y => {
    const row = Array(side[0].length).fill(0);
    for (let j = 0; j < dim; j++) {
      const x = y ^ (1 << j);
      row[slot[representative[x]]] += canonical(y, j) * multiplier[x];
    }
    return row;
  });
  const lift = (even, odd) => representative.map((y, x) =>
    (weight(y) % 2 ? odd : even)[slot[y]] * multiplier[x]
  );
  return { matrix, lift };
}

function asSigning(spins, basis, expected, unit = false) {
  const dim = unit ? 7 : 8;
  const holes = spins.map(x => x === 0);
  const filled = spins.slice();
  if (!unit) {
    const { lift } = quotient(dim, basis);
    const filler = lift(Array(8).fill(1), Array(8).fill(1));
    for (let x = 0; x < filled.length; x++) if (holes[x]) {
      filled[x] = filler[x];
    }
  }
  const leafMask = (1 << dim) - 1;
  function edge(x, j) {
    const y = x & leafMask;
    const z = y ^ (1 << j);
    const central = v => holes[v] ? 1 : -1;
    if (j === 8) return central(y);
    if (unit && j === 7) return sign(weight(y));
    const lower = canonical(y, j) * filled[y] * filled[z];
    return x < 256 ? lower : lower * central(y) * central(z);
  }
  const periods = unit ? [...basis, 128] : basis;
  let positive = 0, squares = 0;
  for (let x = 0; x < 512; x++) for (let j = 0; j < 9; j++) {
    const a = edge(x, j);
    if (a !== edge(x ^ (1 << j), j)) throw Error("edge endpoint mismatch");
    if (periods.some(v => edge(x ^ v, j) !== a)) throw Error("missing period");
    if (!(x & (1 << j)) && a === 1) positive++;
    for (let k = j + 1; k < 9; k++) if (!(x & ((1 << j) | (1 << k)))) {
      const face = [a, edge(x, k), edge(x ^ (1 << k), j), edge(x ^ (1 << j), k)];
      if (face.every(s => s === 1) || face.reduce((p, s) => p * s, 1) !== (k === 8 ? 1 : -1)) {
        throw Error("wrong square");
      }
      squares++;
    }
  }
  if (positive !== expected || squares !== 4608) throw Error("unexpected signing totals");
  console.log({ periods, positive, squares });
}

const evenBasis = [15, 51, 85, 255];
const evenCube = quotient(8, evenBasis);
asSigning(evenCube.lift(Array(8).fill(-1), [0, 1, -1, 0, -1, 0, 0, -1]), evenBasis, 1344);

const unitBasis = [15, 51, 85];
const unitCube = quotient(7, unitBasis);
asSigning(unitCube.lift(Array(8).fill(-1), [-1, 1, -1, 1, -1, -1, 1, -1]), unitBasis, 1312, true);

const C = unitCube.matrix;
const transpose = C[0].map((_, j) => C.map(row => row[j]));
for (const matrix of [C, transpose]) {
  const maxima = Array(9).fill(-1);
  for (let n = 0; n < 3 ** 8; n++) {
    const a = Array.from({ length: 8 }, (_, i) => Math.floor(n / 3 ** i) % 3 - 1);
    const k = a.filter(x => !x).length;
    const field = matrix.map(row => row.reduce((sum, c, j) => sum + c * a[j], 0));
    maxima[k] = Math.max(maxima[k], k + field.reduce((sum, h) => sum + Math.abs(h), 0));
  }
  if (maxima.join() !== "18,18,18,18,18,16,14,14,8") throw Error("unexpected quotient profile");
  console.log({ maxima });
}
