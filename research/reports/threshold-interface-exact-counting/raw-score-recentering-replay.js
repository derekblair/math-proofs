'use strict';

function assert(value, detail) {
  if (!value) throw Error(detail);
}

function factorial(n) {
  let value = 1n;
  for (let i = 2; i <= n; i++) value *= BigInt(i);
  return value;
}

function determinant(matrix) {
  if (!matrix.length) return 1n;
  return matrix[0].reduce((total, weight, i) => {
    if (!weight) return total;
    const minor = matrix.slice(1).map(row => row.filter((_, j) => j !== i));
    return total + (i % 2 ? -1n : 1n) * weight * determinant(minor);
  }, 0n);
}

function combinations(values, size) {
  const output = [];
  function walk(start, chosen) {
    if (chosen.length === size) {
      output.push(chosen);
      return;
    }
    for (let i = start; i <= values.length - (size - chosen.length); i++) {
      walk(i + 1, [...chosen, values[i]]);
    }
  }
  walk(0, []);
  return output;
}

function bits(label, coordinates) {
  return coordinates.map((_, i) => BigInt((label >> i) & 1));
}

function bases(coords, order) {
  const labels = Array.from({length: 2 ** coords.length}, (_, i) => i);
  const columns = combinations(coords.map((_, i) => i), order);
  return combinations(labels, order + 1).flatMap(labels => {
    const points = labels.map(label => bits(label, coords));
    const directions = points.slice(1).map(row => row.map((v, j) => v - points[0][j]));
    const isIndependent = columns.some(column => determinant(
      directions.map(row => column.map(i => row[i]))
    ) !== 0n);
    return isIndependent ? [labels] : [];
  });
}

function embed(label, coords) {
  return coords.reduce((mask, bit, i) => mask | (((label >> i) & 1) << (bit - 1)), 0);
}

const result = {splits: 0, mixedMinors: 0, circuitScores: 0, fiberChecks: 0};
for (let n = 2; n <= 6; n++) {
  const n2 = BigInt(n * n);
  const t = 2n + factorial(n) * n2 ** BigInt(n);
  const scale = 1n + factorial(n) * (n2 * t ** n2) ** BigInt(n);
  const labels = Array.from({length: n}, (_, i) => i + 1);
  const gates = combinations(labels, 2).map(([i,j]) => ({
    mask: (1 << (i-1)) | (1 << (j-1)), weight: t ** BigInt(i*j)
  }));
  const inputs = Array.from({length:2**n}, (_, i) => i);
  const perturbation = inputs.map(mask => gates.reduce((sum, gate) =>
    sum + ((mask & gate.mask) === gate.mask ? gate.weight : 0n), 0n));
  // A signed sum of two threshold tests, with intentional equality cases.
  function original(mask) {
    const first = (mask & 1) - ((mask >> 1) & 1) + ((mask >> 2) & 1);
    const second = labels.reduce((sum, i) => sum + (i - 3) * ((mask >> (i-1)) & 1), 0);
    return ((first >= 1) ? -7n : 0n) + ((second >= 0) ? 4n : 0n);
  }
  const rewritten = inputs.map(mask => scale*original(mask) + perturbation[mask]);
  for (const mask of inputs) {
    assert(perturbation[mask] < scale, 'scale insufficient');
    for (const theta of [-8n, -7n, -3n, 0n, 4n, 5n]) {
      assert((original(mask) >= theta) === (rewritten[mask] >= scale * theta), 'decision changed');
      result.circuitScores++;
    }
  }
  for (let split = 1; split < 2**n - 1; split++) {
    const left = labels.filter(i => (split >> (i-1)) & 1);
    const right = labels.filter(i => !((split >> (i-1)) & 1));
    result.splits++;
    for (let dimension = 1; dimension <= Math.min(left.length,right.length); dimension++) {
      const leftBases = bases(left, dimension).map(b => b.map(x => embed(x,left)));
      const rightBases = bases(right, dimension).map(b => b.map(y => embed(y,right)));
      for (const [x0,...xs] of leftBases) {
        for (const [y0,...ys] of rightBases) {
          const mixed = scores => xs.map(x => ys.map(y =>
            scores[x | y] - scores[x | y0] - scores[x0 | y] + scores[x0 | y0]));
          const d = determinant(mixed(perturbation));
          const transformed = determinant(mixed(rewritten));
          assert(d !== 0n && d > -scale && d < scale, 'perturbation mixed minor');
          assert((transformed - d) % scale === 0n && transformed !== 0n, 'transformed mixed minor');
          result.mixedMinors++;
        }
        for (const scalar of [-2n,-1n,0n,1n,2n]){
          const coefficients = xs.map((_, i) => i === 0 ? 1n : scalar * BigInt(i));
          const byValue = new Map();
          for (const rawRight of inputs.slice(0,2**right.length)) {
            const y = embed(rawRight, right);
            const value = xs.reduce((sum, x, i) =>
              sum + coefficients[i] * (rewritten[x | y] - rewritten[x0 | y]), 0n);
            const multiplicity = (byValue.get(value) ?? 0) + 1;
            assert(multiplicity <= 2**(dimension - 1), 'fiber exceeds upper bound');
            byValue.set(value,multiplicity);
          }
          result.fiberChecks++;
        }
      }
    }
  }
}
console.log(JSON.stringify(result));