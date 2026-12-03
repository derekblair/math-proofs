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

function mixedSearch(X, batchLength, minimum = 2, report = null) {
  if (X < 1n || (minimum !== 2 && minimum !== 3)) throw new Error("bad endpoint bound or threshold");
  const cutoff = Number(root(X, BigInt(2 * minimum + 1))) + 1;
  if (!Number.isSafeInteger(cutoff)) throw new Error("cutoff exceeds this reference implementation");
  if (batchLength === undefined) batchLength = cutoff;
  if (!Number.isSafeInteger(batchLength) || batchLength <= 0) throw new Error("bad batch size");
  const primeProduct = productTree(primesThrough(cutoff)).at(-1)[0];
  const hits = [];
  let batch = [];
  let checked = 0;
  function flush() {
    if (!batch.length) return;
    const candidates = batch.flatMap(({ b, d, neighbor }) => [b, d, neighbor]);
    const residues = remainders(primeProduct, candidates);
    for (let i = 0; i < batch.length; i++) {
      const { b, d, cubefull, neighbor } = batch[i];
      const bRadical = gcd(b, residues[3 * i]);
      const dRadical = gcd(d, residues[3 * i + 1]);
      if (gcd(b / bRadical, bRadical) !== 1n ||
          gcd(d / dRadical, dRadical) !== 1n) continue;
      checked++;
      const radical = gcd(neighbor, residues[3 * i + 2]);
      if (neighbor % (radical ** BigInt(minimum))) continue;
      let cofactor = neighbor;
      for (;;) {
        const shared = gcd(cofactor, radical);
        if (shared === 1n) break;
        cofactor /= shared;
      }
      if (perfectPower(cofactor, minimum)) {
        const pair = cubefull < neighbor ? [cubefull, neighbor, 1] : [neighbor, cubefull, 0];
        if (report) report(pair);
        else hits.push(pair);
      }
    }
    batch = [];
  }
  for (let b = 1n; b ** 4n <= X; b++) {
    for (let d = 1n; b ** 4n * d ** 5n <= X; d++) {
      if (gcd(b, d) !== 1n) continue;
      const coefficient = b ** 4n * d ** 5n;
      for (let a = 1n; a ** 3n * coefficient <= X; a++) {
        const cubefull = a ** 3n * coefficient;
        for (const neighbor of [cubefull - 1n, cubefull + 1n]) {
          if (neighbor < 1n || neighbor > X) continue;
          batch.push({ b, d, cubefull, neighbor });
          if (batch.length === batchLength) flush();
        }
      }
    }
  }
  flush();
  return { checked, hits: hits.map(row => row.join(",")).sort() };
}

function literalSearch(X, minimum = 2) {
  const valuations = new Uint8Array(X + 1);
  valuations.fill(255);
  for (const bigintPrime of primesThrough(X)) {
    const p = Number(bigintPrime);
    for (let n = p; n <= X; n += p) {
      let cofactor = n, exponent = 0;
      while (cofactor % p === 0) { cofactor /= p; exponent++; }
      valuations[n] = Math.min(valuations[n], exponent);
    }
  }
  const hits = [];
  let checked = 0;
  for (let n = 1; n <= X; n++) {
    if (valuations[n] >= 3) checked += Number(n > 1) + Number(n < X);
    if (n === X) continue;
    if (valuations[n] >= minimum && valuations[n + 1] >= 3) hits.push([n, n + 1, 0].join(","));
    if (valuations[n] >= 3 && valuations[n + 1] >= minimum) hits.push([n, n + 1, 1].join(","));
  }
  return { checked, hits: hits.sort() };
}

if (require.main !== module) {
  module.exports = { gcd, root, productTree, remainders, primesThrough, perfectPower };
} else if (process.argv.length > 2) {
  const X=BigInt(process.argv[2]);
  const minimum=process.argv.length>3 ? Number(process.argv[3]) : 2;
  const size=process.argv.length>4 ? Number(process.argv[4]) : undefined;
  const result=mixedSearch(X,size,minimum,p=>console.log(p.map(String).join(" ")));
  console.log("X",String(X),"neighbor exponent threshold",minimum,"oriented tests",result.checked);
} else {
  for (const minimum of [2,3]) {
    for (const X of [1,2,8,9,64,1000,12167,12168,100000,1000000]) {
      const oracle=literalSearch(X,minimum);
      for (const size of [1,7,47,128]) {
        const result=mixedSearch(BigInt(X),size,minimum);
        if(JSON.stringify(result)!==JSON.stringify(oracle))throw new Error({minimum,X,size});
      }
    }
  }
  console.log("80 valuation-sieve cross-checks passed");
}
