"use strict";

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function root(n, exponent) {
  let low = 0n;
  let high = 1n << BigInt(Math.ceil(n.toString(2).length / Number(exponent)));
  while (high - low > 1n) {
    const middle = (low + high) / 2n;
    if (middle ** exponent <= n) low = middle;
    else high = middle;
  }
  return low;
}

function productTree(values) {
  const levels = [values];
  while (levels.at(-1).length > 1) {
    const previous = levels.at(-1);
    const current = [];
    for (let i = 0; i < previous.length; i += 2) {
      current.push(previous[i] * (previous[i + 1] ?? 1n));
    }
    levels.push(current);
  }
  return levels;
}

function remainders(number, values) {
  const levels = productTree(values);
  let row = [number % levels.at(-1)[0]];
  for (let depth = levels.length - 2; depth >= 0; depth--) {
    row = levels[depth].map((divisor, i) => row[Math.floor(i / 2)] % divisor);
  }
  return row;
}

function primesThrough(bound) {
  const composite = new Uint8Array(bound + 1);
  const primes = [];
  for (let p = 2; p <= bound; p++) {
    if (composite[p]) continue;
    primes.push(BigInt(p));
    for (let multiple = p * p; multiple <= bound; multiple += p) composite[multiple] = 1;
  }
  return primes;
}

function perfectPower(n, minimum = 2) {
  if (n === 1n) return true;
  for (let e = BigInt(minimum); e <= BigInt(n.toString(2).length); e++) {
    if (root(n, e) ** e === n) return true;
  }
  return false;
}

function kernelTuples(k, limit, emit) {
  function visit(r, coefficient, product, factors) {
    if (r === k) { emit(coefficient, factors); return; }
    for (let b = 1n;; b++) {
      const next = coefficient * (b ** BigInt(k + r));
      if (next > limit) break;
      if (gcd(b, product) === 1n) visit(r + 1, next, b * product, [...factors, b]);
    }
  }
  visit(1, 1n, 1n, []);
}

function solvePair(A, B, X, k, report) {
  const e = BigInt(k), Q = root(X / B, e);
  const S = 16n * Q * Q;
  if (Q === 0n) return;
  const tryFraction = (p, q) => {
    if (p <= 0n || q <= 0n || q > Q) return;
    const lo = A * p ** e, hi = B * q ** e;
    if (hi - lo === 1n) report(lo, hi);
  };
  for (const q of [1n, 2n]) tryFraction(root((B * q ** e - 1n) / A, e), q);
  // Only the precision inequality S >= 16 Q^2 is used.
  let num = root((B * S ** e) / A, e), den = S;
  let pm = 0n, p = 1n, qm = 1n, q = 0n;
  while (den) {
    const a = num / den;
    [p, pm] = [a * p + pm, p]; [q, qm] = [a * q + qm, q];
    if (q > Q) break;
    if (q >= 3n) tryFraction(p, q);
    [num, den] = [den, num % den];
  }
}

function search(X, k = 3, T = undefined, batchLength = undefined, onMatch = undefined) {
  if (X < 1n || !Number.isSafeInteger(k) || k < 2) throw Error("bad parameters");
  const e = BigInt(k);
  if (T === undefined) T = root(X ** (e + 1n), 2n * e + 1n);
  if (T < 1n || T > X) throw Error("invalid kernel threshold");
  const cutoff = Number(root(X, 2n * e + 1n)) + 1;
  if (!Number.isSafeInteger(cutoff)) throw Error("make the reference sieve segmented first");
  if (batchLength === undefined) batchLength = cutoff;
  if (!Number.isSafeInteger(batchLength) || batchLength <= 0) throw Error("invalid batch length");
  const P = productTree(primesThrough(cutoff)).at(-1)[0];
  let batch = [];
  let pairs = 0, small = 0, tail = 0, minimum = null;
  function report(lo, hi) {
    if (minimum === null || lo < minimum) minimum = lo;
    if (onMatch) onMatch(lo, hi);
  }
  function squarefree(b, R) {
    const r = gcd(b, R);
    return gcd(b / r, r) === 1n;
  }
  function flush() {
    if (!batch.length) return;
    const vals = batch.flatMap(o => [...o.factors, o.neighbor]);
    const residues = remainders(P, vals);
    for (let i = 0; i < batch.length; ++i) {
      const { n, neighbor, factors } = batch[i];
      if (!factors.every((b, j) => squarefree(b, residues[i * k + j]))) continue;
      tail++;
      const r = gcd(neighbor, residues[i * k + k - 1]);
      if (neighbor % r ** e !== 0n) continue;
      let h = neighbor;
      for (let g; (g = gcd(h, r)) !== 1n;) h /= g;
      if (perfectPower(h, k)) report(n < neighbor ? n : neighbor, n < neighbor ? neighbor : n);
    }
    batch = [];
  }
  const kernels = [];
  const smallLimit = Number(root(T, e + 1n));
  if (!Number.isSafeInteger(smallLimit)) throw Error("small kernel sieve too large for control");
  const square = new Uint8Array(smallLimit + 1);
  for (let p = 2; p * p <= smallLimit; p++) {
    // Crossing off squares of composite integers is harmless.
    for (let j = p * p; j <= smallLimit; j += p * p) square[j] = 1;
  }
  kernelTuples(k, T, (A, factors) => {
    if (factors.every(b => !square[Number(b)])) kernels.push(A);
  });
  small = kernels.length;
  for (const A of kernels) for (const B of kernels) {
    if (gcd(A, B) !== 1n) continue;
    pairs++;
    solvePair(A, B, X, k, report);
  }
  kernelTuples(k, X, (A, factors) => {
    if (A <= T) return;
    for (let a = 1n; A * a ** e <= X; ++a) {
      const n = A * a ** e;
      for (const neighbor of [n - 1n, n + 1n]) {
        if (neighbor < 1n || neighbor > X) continue;
        batch.push({ n, neighbor, factors });
        if (batch.length === batchLength) flush();
      }
    }
  });
  flush();
  return { small, pairs, tail, minimum };
}

function literal(X, k) {
  const v = new Uint8Array(X + 1).fill(255);
  for (const p1 of primesThrough(X)) {
    const p = Number(p1);
    for (let n = p; n <= X; n += p) {
      let m = n, e = 0;
      while (m % p === 0) { m /= p; e++; }
      v[n] = Math.min(v[n], e);
    }
  }
  const hits = [];
  for (let n=1; n<X; ++n) if (v[n] >= k && v[n+1] >= k) hits.push(String(n));
  return hits.join(",");
}

if (process.argv.length > 2) {
  const X=BigInt(process.argv[2]), k=Number(process.argv[3] ?? "3");
  const s=search(X,k);
  console.log("X",String(X),"k",k,"small kernels",s.small,"coprime kernel pairs",s.pairs,
    "oriented large-kernel tests",s.tail,"least hit",String(s.minimum));
} else {
  let checks=0, nontrivial=0;
  for (const k of [2,3,4,5]) {
    // Test the approximation directly, even where the open search has no positive witness.
    for (let A=1n; A<=45n; A++) for (let B=1n; B<=45n; B++) {
      const r = new Set(), s = new Set(), X=100000n, e=BigInt(k);
      solvePair(A,B,X,k,n=>r.add(String(n)));
      for (let q=1n; B*q**e<=X; q++) {
        const n=B*q**e-1n;
        if (n>0n && n % A === 0n && A*root(n/A,e)**e===n) {
          s.add(String(n)); if (q>=3n) nontrivial++;
        }
      }
      if ([...r].sort().join(",")!==[...s].sort().join(",")) throw Error("pair mismatch");
      checks++;
    }
    for (const X of [1,8,9,63,64,1000,13000,50000,1000000]) {
      const oracle=literal(X,k);
      for (const T of [1n,root(BigInt(X),2n),BigInt(X),undefined]) {
        if (T===BigInt(X) && X===1000000) continue;
        const hits=new Set();
        search(BigInt(X),k,T,17,(n)=>hits.add(String(n)));
        if ([...hits].sort((a,b)=>Number(a)-Number(b)).join(",")!==oracle) throw Error("search mismatch");
        checks++;
      }
    }
  }
  // Dense positive controls: generate signed binomial equations, not k-full hits.
  // A=1; choose coprime p,q and solve B q^k = p^k + 1 using p == -1 mod q^k for odd k.
  for (const k of [3,5,7]) for (const q of [3n,4n,11n,17n,31n]) {
    const e=BigInt(k), p=q**e-1n, n=p**e, B=(n+1n)/q**e;
    const got=[];
    solvePair(1n,B,n+1n,k,lo=>got.push(lo));
    if (!got.includes(n)) throw Error("constructed positive missing");
    nontrivial++; checks++;
  }
  console.log(checks,"exact cross-checks passed,",nontrivial,"positive convergent-path controls");
}
