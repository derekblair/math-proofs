"use strict";

// Ranked zeta transforms, polynomial product at each subset, and Möbius inversion.
// Degree k truncation suffices since the answer for S is retrieved at degree |S|.
function subsetConvolution(k, a, b, pop) {
  const n = 1 << k;
  const tables = [a, b].map(f => {
    const t = Array.from({length: k + 1}, () => Array(n).fill(0n));
    for (let s = 0; s < n; s++) t[pop[s]][s] = f[s];
    for (let bit = 1; bit < n; bit <<= 1)
      for (let s = 0; s < n; s++) if (s & bit)
        for (let d = 0; d <= k; d++) t[d][s] += t[d][s ^ bit];
    return t;
  });
  const [u, v] = tables;
  const z = Array.from({length: k + 1}, () => Array(n).fill(0n));
  for (let s = 0; s < n; s++)
    for (let d = 0; d <= k; d++)
      for (let i = 0; i <= d; i++) z[d][s] += u[i][s] * v[d-i][s];
  for (let bit = 1; bit < n; bit <<= 1)
    for (let s = 0; s < n; s++) if (s & bit)
      for (let d = 0; d <= k; d++) z[d][s] -= z[d][s ^ bit];
  return pop.map((d, s) => z[d][s]);
}

function replay() {
  let comparedBands = 0;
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
      const weights = orders.map((e, s) => (s & ~active) ? 0n : e * choose[pop[s]]);
      const fast = subsetConvolution(k, dp, weights, pop).map((v, s) => ideal[s] ? v : 0n);
      if (fast.some((v, s) => v !== next[s])) throw Error("fast band");
      comparedBands++;
      dp = fast;
    }
    return dp[full];
  }

  function marginal(n, ranges, pred, x, rank) {
    const restricted = ranges.map(([l, u], j) =>
      j === x && rank <= u ? [l, rank - 1n] : [l, u]);
    return count(n, restricted, pred);
  }

  function optimal(n, ranges, pred) {
    const total = count(n, ranges, pred);
    let best = { score: 0n, pair: null, total };
    function consider(num, pair) {
      const score = num < total - num ? num : total - num;
      if (score > best.score) best = { score, pair, total };
    }
    if (total === 0n) return best;
    for (let x = 0; x < ranges.length; x++) {
      for (let y = x + 1; y < ranges.length; y++) {
        const forced = pred.slice();
        forced[y] |= 1 << x;
        consider(count(n, ranges, forced), [x, y]);
      }
      // Ranks 0 and n+1 are sentinels with counts 0 and total.
      let lo = 0n, hi = n + 1n;
      let lowCount = 0n, highCount = total;
      while (hi - lo > 1n) {
        const mid = (lo + hi) / 2n;
        const num = marginal(n, ranges, pred, x, mid);
        if (2n * num >= total) [hi, highCount] = [mid, num];
        else [lo, lowCount] = [mid, num];
      }
      if (lo > 0n) consider(lowCount, [x, "chain", lo]);
      if (hi <= n) consider(highCount, [x, "chain", hi]);
    }
    return best;
  }

  function brute(n, ranges, pred) {
    const k = ranges.length;
    const orders = [];
    function visit(gap, mask, word) {
      if (gap === n && mask === (1 << k) - 1) {
        orders.push(word);
        return;
      }
      if (gap < n) visit(gap + 1, mask, [...word, k + gap]);
      for (let j = 0; j < k; j++) {
        const bit = 1 << j;
        if ((mask & bit) || (pred[j] & mask) !== pred[j]) continue;
        if (BigInt(gap) < ranges[j][0] || BigInt(gap) > ranges[j][1]) continue;
        visit(gap, mask | bit, [...word, j]);
      }
    }
    visit(0, 0, []);
    let maximum = 0n;
    const counts = Array.from({length: k + n}, () => Array(k + n).fill(0n));
    const total = BigInt(orders.length);
    for (let i = 0; i < k + n; i++) {
      for (let j = i + 1; j < k + n; j++) {
        const num = BigInt(orders.filter(w => w.indexOf(i) < w.indexOf(j)).length);
        counts[i][j] = num;
        const score = num < total - num ? num : total - num;
        if (score > maximum) maximum = score;
      }
    }
    return { total, maximum, counts };
  }

  let seed = 10451;
  function random(n) {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return (seed >>> 8) % n;
  }
  let fixtures = 0, marginals = 0, witnessChecks = 0;
  for (let k = 0; k <= 5; k++) {
    for (let z = 0; z < 160; z++) {
      const n = random(8);
      const ranges = Array.from({length: k}, () => {
        const a = random(n + 1);
        const b = random(n + 1);
        return [BigInt(Math.min(a, b)), BigInt(Math.max(a, b))];
      });
      const pred = Array.from({length: k}, (_, j) => random(1 << j));
      const ref = brute(n, ranges, pred);
      const got = optimal(BigInt(n), ranges, pred);
      if (got.total !== ref.total || got.score !== ref.maximum) throw Error("count or optimum");
      for (let x = 0; x < k; x++) {
        for (let y = x + 1; y < k; y++) {
          const forced = pred.slice();
          forced[y] |= 1 << x;
          if (count(BigInt(n), ranges, forced) !== ref.counts[x][y]) throw Error("exception marginal");
          marginals++;
        }
        for (let r = 1; r <= n; r++) {
          if (marginal(BigInt(n), ranges, pred, x, BigInt(r)) !== ref.counts[x][k + r - 1]) {
            throw Error("chain marginal");
          }
          marginals++;
        }
      }
      if (got.pair) {
        const [x, y, rank] = got.pair;
        const num = ref.counts[x][y === "chain" ? k + Number(rank) - 1 : y];
        if ((num < ref.total - num ? num : ref.total - num) !== got.score) throw Error("witness");
        witnessChecks++;
      }
      fixtures++;
    }
  }
  const n = 10n ** 120n + 48n;
  const uniform = optimal(n, [[0n, n]], [0]);
  if (uniform.total !== n + 1n || uniform.score !== (n + 1n) / 2n) throw Error("huge uniform");
  const offset = n / 3n;
  const interval = optimal(n, [[offset, offset + 2n]], [0]);
  if (interval.total !== 3n || interval.score !== 1n) throw Error("huge tight threshold");
  const hugeAntichain = optimal(n, Array.from({length: 4}, () => [0n, n]), [0, 0, 0, 0]);
  const antichainTotal = (n + 1n) * (n + 2n) * (n + 3n) * (n + 4n);
  if (hugeAntichain.total !== antichainTotal || 2n * hugeAntichain.score !== antichainTotal) {
    throw Error("huge four exceptions");
  }
  if (count(9n, [[0n, 9n], [0n, 9n]], [2, 1]) !== 0n) throw Error("cyclic forced comparison");
  return { fixtures, marginals, witnessChecks, comparedBands, hugeControls: 3, cycleControls: 1 };
}

console.log(replay());

