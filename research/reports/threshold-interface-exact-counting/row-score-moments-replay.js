'use strict';

function check(condition, message) {
  if (!condition) throw new Error(message);
}

function allAssignments(variables) {
  return Array.from({ length: 2 ** variables }, (_, mask) =>
    Array.from({ length: variables }, (_, bit) => (mask >> bit) & 1));
}

function dot(values, bits) {
  return values.reduce((total, value, i) => total + value * BigInt(bits[i]), 0n);
}

// Data points precede queries at equal coordinates for closed dominance.
function dominance(points, queries, columns) {
  const counts = queries.map(() => 0n);
  function process(data, query, coordinate) {
    if (data.length === 0 || query.length === 0) return;
    if (coordinate === columns.length) {
      for (const entry of query) counts[entry.index] += BigInt(data.length);
      return;
    }
    const column = columns[coordinate];
    const records = [...data, ...query].sort((a, b) => {
      if (a.values[column] < b.values[column]) return -1;
      if (a.values[column] > b.values[column]) return 1;
      return Number(a.isQuery) - Number(b.isQuery);
    });
    const middle = Math.floor(records.length / 2);
    const low = records.slice(0, middle);
    const high = records.slice(middle);
    const lowData = low.filter(entry => !entry.isQuery);
    const highQueries = high.filter(entry => entry.isQuery);
    process(lowData, low.filter(entry => entry.isQuery), coordinate);
    process(high.filter(entry => !entry.isQuery), highQueries, coordinate);
    process(lowData, highQueries, coordinate + 1);
  }
  process(
    points.map(values => ({ values, isQuery: false })),
    queries.map((values, index) => ({ values, index, isQuery: true })),
    0
  );
  return counts;
}

function determinant(matrix) {
  const reduced = matrix.map(row => [...row]);
  let divisor = 1n;
  let sign = 1n;
  for (let pivotIndex = 0; pivotIndex + 1 < reduced.length; pivotIndex++) {
    const swapIndex = reduced.findIndex((row, index) =>
      index >= pivotIndex && row[pivotIndex] !== 0n);
    if (swapIndex === -1) return 0n;
    if (swapIndex !== pivotIndex) {
      [reduced[swapIndex], reduced[pivotIndex]] = [reduced[pivotIndex], reduced[swapIndex]];
      sign = -sign;
    }
    const pivot = reduced[pivotIndex][pivotIndex];
    for (let i = pivotIndex + 1; i < reduced.length; i++) {
      for (let j = pivotIndex + 1; j < reduced.length; j++) {
        const numerator = pivot * reduced[i][j] - reduced[i][pivotIndex] * reduced[pivotIndex][j];
        check(numerator % divisor === 0n, 'nonintegral Bareiss division');
        reduced[i][j] = numerator / divisor;
      }
      reduced[i][pivotIndex] = 0n;
    }
    divisor = pivot;
  }
  return sign * reduced.at(-1).at(-1);
}

function cramer(matrix, rhs) {
  const divisor = determinant(matrix);
  check(divisor !== 0n, 'singular coefficient system');
  return rhs.map((_, column) => {
    const numerator = determinant(matrix.map((row, i) =>
      row.map((value, j) => j === column ? rhs[i] : value)));
    check(numerator % divisor === 0n, 'expected integer solution');
    return numerator / divisor;
  });
}

function gcd(first, second) {
  let a = first < 0n ? -first : first;
  let b = second < 0n ? -second : second;
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function primitive(values) {
  while (values.at(-1) === 0n) values.pop();
  const common = values.reduce(gcd, 0n);
  return common > 1n ? values.map(value => value / common) : values;
}

function negativeRemainder(dividend, divisor) {
  let remainder = [...dividend];
  const leading = divisor.at(-1);
  const scale = leading < 0n ? -leading : leading;
  const sign = leading < 0n ? -1n : 1n;
  while (remainder.length >= divisor.length) {
    const shift = remainder.length - divisor.length;
    const multiple = sign * remainder.at(-1);
    remainder = remainder.map((value, index) =>
      scale * value - multiple * (divisor[index - shift] ?? 0n));
    remainder = primitive(remainder);
  }
  return remainder.map(value => -value);
}

function integerRoots(polynomial, scoreMin, scoreMax) {
  const derivative = polynomial.slice(1).map((value, index) => value * BigInt(index + 1));
  const chain = [polynomial, primitive(derivative)];
  while (chain.at(-1).length > 1) {
    const next = negativeRemainder(chain.at(-2), chain.at(-1));
    check(next.length > 0, 'annihilator needs to be square-free');
    chain.push(next);
  }
  function variations(twiceValue) {
    let previous = 0n;
    let changes = 0;
    for (const coefficients of chain) {
      let numerator = 0n;
      let denominator = 1n;
      for (let i = coefficients.length - 1; i >= 0; i--) {
        numerator = numerator * twiceValue + coefficients[i] * denominator;
        denominator *= 2n;
      }
      if (numerator === 0n) continue;
      if (previous !== 0n && (numerator < 0n) !== (previous < 0n)) changes++;
      previous = numerator;
    }
    return changes;
  }
  const roots = [];
  function isolate(low, high, leftVariations, rightVariations) {
    if (leftVariations === rightVariations) return;
    if (low === high) {
      check(leftVariations - rightVariations === 1, 'multiple roots in unit interval');
      check(polynomial.reduceRight((value, coefficient) => value * low + coefficient, 0n) === 0n,
        'expected an exact integer root');
      roots.push(low);
      return;
    }
    const middle = low + (high - low) / 2n;
    const middleVariations = variations(2n * middle + 1n);
    isolate(low, middle, leftVariations, middleVariations);
    isolate(middle + 1n, high, middleVariations, rightVariations);
  }
  isolate(scoreMin, scoreMax, variations(2n * scoreMin - 1n), variations(2n * scoreMax + 1n));
  return roots;
}

function recover(moments, cap, scoreMin, scoreMax) {
  for (let r = 1; r <= cap; r++) {
    const hankel = Array.from({ length: r + 1 }, (_, i) =>
      Array.from({ length: r + 1 }, (_, j) => moments[i + j]));
    if (determinant(hankel) !== 0n) continue;
    const polynomial = [...cramer(
      hankel.slice(0, r).map(row => row.slice(0, r)),
      hankel.slice(0, r).map(row => -row[r])
    ), 1n];
    const roots = integerRoots(polynomial, scoreMin, scoreMax);
    check(roots.length === r, 'unexpected number of roots');
    const vandermonde = Array.from({ length: r }, (_, exponent) =>
      roots.map(root => root ** BigInt(exponent)));
    const masses = cramer(vandermonde, moments.slice(0, r));
    return new Map(roots.map((root, i) => [root, masses[i]]));
  }
  return null;
}

function evaluateCircuit(gates, leftBits, rightBits) {
  return gates.reduce((score, gate) =>
    dot(gate.left, leftBits) + dot(gate.right, rightBits) >= gate.theta
      ? score + gate.top : score, 0n);
}

function momentsFromOrthants(gates, leftAssignments, rightAssignments, degree) {
  const points = rightAssignments.map(right => gates.map(gate => -dot(gate.right, right)));
  const queries = leftAssignments.map(left => gates.map(gate => dot(gate.left, left) - gate.theta));
  const byMask = new Map();
  const result = queries.map(() => Array(degree + 1).fill(0n));
  let polynomial = new Map([[0, 1n]]);
  for (let exponent = 0; exponent <= degree; exponent++) {
    for (const [mask, coefficient] of polynomial) {
      if (coefficient === 0n) continue;
      if (!byMask.has(mask)) {
        const columns = gates.flatMap((_, i) => mask & (1 << i) ? [i] : []);
        byMask.set(mask, dominance(points, queries, columns));
      }
      byMask.get(mask).forEach((count, i) => result[i][exponent] += coefficient * count);
    }
    const next = new Map();
    for (const [mask, coefficient] of polynomial) {
      if (coefficient === 0n) continue;
      gates.forEach((gate, i) => {
        const newMask = mask | (1 << i);
        next.set(newMask, (next.get(newMask) ?? 0n) + coefficient * gate.top);
      });
    }
    polynomial = next;
  }
  return { result, orthants: byMask.size };
}

let seed = 0x5385937;
function random(bound) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return (seed >>> 9) % bound;
}

const totals = { circuits: 0, rows: 0, certified: 0, fallback: 0, orthants: 0, barrierExamples: 0 };
for (let sample = 0; sample < 450; sample++) {
  const leftSize = 1 + random(4);
  const rightSize = 1 + random(4);
  const cap = 1 + random(5);
  const gates = Array.from({ length: 1 + random(8) }, () => ({
    left: Array.from({ length: leftSize }, () => BigInt(random(9) - 4)),
    right: Array.from({ length: rightSize }, () => BigInt(random(9) - 4)),
    theta: BigInt(random(13) - 6),
    top: BigInt(random(17) - 8) * (sample >= 400 ? (1n << 130n) + BigInt(random(99)) : 1n),
  }));
  const left = allAssignments(leftSize);
  const right = allAssignments(rightSize);
  const lower = gates.reduce((v, g) => v + (g.top < 0n ? g.top : 0n), 0n);
  const upper = gates.reduce((v, g) => v + (g.top > 0n ? g.top : 0n), 0n);
  const threshold = BigInt(random(15) - 7);
  const {result, orthants} = momentsFromOrthants(gates, left, right, 2 * cap);
  totals.orthants += orthants;
  totals.circuits++;
  left.forEach((a, index) => {
    totals.rows++;
    const literal = new Map();
    for (const b of right) {
      const score = evaluateCircuit(gates, a, b);
      literal.set(score, (literal.get(score) ?? 0n) + 1n);
    }
    for (const [exponent, moment] of result[index].entries()) {
      const expected = [...literal].reduce((s, [score, mass]) =>
        s + (score ** BigInt(exponent)) * mass, 0n);
      check(expected === moment, 'orthant moment disagrees with literal evaluation');
    }
    const inferred = recover(result[index], cap, lower, upper);
    if (inferred === null) {
      check(literal.size > cap, 'false rejection');
      totals.fallback++;
      return;
    }
    totals.certified++;
    check(inferred.size === literal.size, 'wrong support size');
    check([...literal].every(([score, mass]) => inferred.get(score) === mass), 'wrong histogram');
    function accepted(histogram) {
      return [...histogram].reduce((count, [score, mass]) =>
        count + (score >= threshold ? mass : 0n), 0n);
    }
    check(accepted(inferred) === accepted(literal), 'wrong tail count');
  });
}

function choose(n, j) {
  let c = 1n;
  for (let i = 1; i <= j; i++) c = c * BigInt(n - i + 1) / BigInt(i);
  return c;
}

for (let degree = 2; degree <= 22; degree++) {
  const plus = new Map();
  const minus = new Map();
  for (let w = 0; w < degree; w++) {
    const parity = w & 1;
    const mass = choose(degree - 1, w);
    const p = w + parity;
    const m = w + 1 - parity;
    plus.set(p, (plus.get(p) ?? 0n) + mass);
    minus.set(m, (minus.get(m) ?? 0n) + mass);
  }
  const moment = (histogram, exponent) => [...histogram].reduce(
    (sum, [score, mass]) => sum + BigInt(score) ** BigInt(exponent) * mass, 0n);
  for (let exponent = 0; exponent < degree; exponent++) {
    check(moment(plus, exponent) === moment(minus, exponent), 'moment barrier mismatch');
  }
  check(moment(plus, degree) !== moment(minus, degree), 'moment barrier overcount');
  for (let t = 1; t <= degree; t++) {
    const tail = histogram => [...histogram].reduce(
      (sum, [score, mass]) => sum + (score >= t ? mass : 0n), 0n);
    check(tail(plus) - tail(minus) === (t % 2 ? -1n : 1n) * choose(degree - 1, t - 1),
      'incorrect tail discrepancy');
  }
  totals.barrierExamples++;
}
console.log(JSON.stringify(totals));
