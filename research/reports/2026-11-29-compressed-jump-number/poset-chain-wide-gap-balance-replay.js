"use strict";

function replay() {
  function count(n, ranges, pred) {
      const k = ranges.length;
      const size = 1 << k;
      const full = size - 1;
      if (ranges.some(([l, u]) => l > u)) return 0n;
      const bounds = [...new Set([0n, n + 1n, ...ranges.flatMap(([l, u]) => [l, u + 1n])])];
      bounds.sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
      const ideal = Array(size).fill(true);
      const orders = Array(size).fill(0n);
      const pop = Array(size).fill(0);
      orders[0] = 1n;
      for (let mask = 1; mask < size; mask++) {
        pop[mask] = 1 + pop[mask & (mask - 1)];
        for (let j = 0; j < k; j++) {
          const bit = 1 << j;
          if (!(mask & bit)) continue;
          if ((pred[j] & mask) !== pred[j]) ideal[mask] = false;
          if (!(pred[j] & mask)) orders[mask] += orders[mask ^ bit];
        }
      }
      let dp = Array(size).fill(0n);
      dp[0] = 1n;
      for (let t = 0; t + 1 < bounds.length; t++) {
        const a = bounds[t], length = bounds[t + 1] - a;
        let active = 0;
        for (let j = 0; j < k; j++) {
          if (ranges[j][0] <= a && a <= ranges[j][1]) active |= 1 << j;
        }
        const choose = [1n];
        for (let d = 1; d <= k; d++) {
          choose[d] = choose[d - 1] * (length + BigInt(d - 1)) / BigInt(d);
        }
        const next = Array(size).fill(0n);
        for (let mask = 0; mask < size; mask++) {
          if (dp[mask] === 0n) continue;
          const candidates = full & active & ~mask;
          for (let extra = candidates; ; extra = (extra - 1) & candidates) {
            const target = mask | extra;
            if (ideal[target]) next[target] += dp[mask] * orders[extra] * choose[pop[extra]];
            if (extra === 0) break;
          }
        }
        dp = next;
      }
      return dp[full];
    }


  function binomial(n, k) {
    let value = 1n;
    for (let j = 1n; j <= k; j++) value = value * (n - j + 1n) / j;
    return value;
  }

  function checkCompositions() {
    let tests = 0;
    for (let m = 1; m <= 9; m++) {
      for (let s = 1; s <= 8; s++) {
        let total = 0n;
        const occupied = Array(m).fill(0n);
        const count = Array(m).fill(0);
        function enumerate(i, left) {
          if (i === m - 1) {
            count[i] = left;
            total++;
            for (let g = 0; g < m; g++) if (count[g] > 0) occupied[g]++;
            return;
          }
          for (let c = 0; c <= left; c++) {
            count[i] = c;
            enumerate(i + 1, left - c);
          }
        }
        enumerate(0, s);
        if (total !== binomial(BigInt(m + s - 1), BigInt(s))) throw Error("total");
        for (const value of occupied) {
          if (value * BigInt(m + s - 1) !== total * BigInt(s)) throw Error("occupancy");
          tests++;
        }
      }
    }
    return tests;
  }

  function cdf(n, ranges, pred, x, rank) {
    const clipped = ranges.map(([l, u], i) =>
      i === x && rank <= u ? [l, rank - 1n] : [l, u]);
    return count(n, clipped, pred);
  }

  function medianPair(n, ranges, pred, x, total) {
    let l = 0n, r = n + 1n, u = 0n, v = total;
    while (r - l > 1n) {
      const m = (l + r) / 2n;
      const p = cdf(n, ranges, pred, x, m);
      if (2n * p >= total) [r, v] = [m, p];
      else [l, u] = [m, p];
    }
    const best = u > total - v ? u : total - v;
    return { gap: l, atom: v - u, best };
  }

  function localBound(ranges, gap) {
    const a = ranges.flatMap(([l, u]) => [l, u + 1n]);
    let left = 0n, right = a.reduce((largest, x) => x > largest ? x : largest, 0n);
    for (const p of a) {
      if (p <= gap && p > left) left = p;
      if (p > gap && p < right) right = p;
    }
    const eligible = BigInt(ranges.filter(([l, u]) => l <= gap && gap <= u).length);
    return [eligible, right - left + eligible - 1n];
  }

  let seed = 42151;
  function random(n) {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return (seed >>> 8) % n;
  }

  const compositionChecks = checkCompositions();
  let posets = 0, labelChecks = 0;
  for (let k = 1; k <= 5; k++) {
    for (let trial = 0; trial < 36; trial++) {
      const n = random(8);
      const original = Array.from({length: k}, () => {
        const a = random(n + 1), b = random(n + 1);
        return [BigInt(Math.min(a, b)), BigInt(Math.max(a, b))];
      });
      const pred = Array.from({length: k}, (_, j) => random(1 << j));
      if (count(BigInt(n), original, pred) === 0n) continue;
      const factor = 2n * BigInt(k) + 2n;
      const size = factor * BigInt(n + 1) - 1n;
      const intervals = original.map(([a, b]) => [factor * a, factor * (b + 1n) - 1n]);
      const total = count(size, intervals, pred);
      for (let x = 0; x < k; x++) {
        const {gap, atom, best} = medianPair(size, intervals, pred, x, total);
        const [numerator, denominator] = localBound(intervals, gap);
        if (atom * denominator > total * numerator) throw Error("point mass");
        if (3n * best <= total || 2n * best + atom < total) throw Error("median balance");
        labelChecks++;
      }
      posets++;
    }
  }
  const huge = 10n ** 120n;
  const total = count(huge, [[0n, huge]], [0]);
  const best = medianPair(huge, [[0n, huge]], [0], 0, total).best;
  if (best !== huge / 2n) throw Error("huge chain");
  const tight = medianPair(2n, [[0n, 2n]], [0], 0, 3n);
  if (3n * tight.best !== 3n) throw Error("tight threshold");
  return {compositionChecks, stretchedPosets: posets, labelChecks, boundaryControls: 2};
}

console.log(replay());
