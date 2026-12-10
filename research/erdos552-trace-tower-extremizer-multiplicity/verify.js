"use strict";

function field(degree, modulus) {
  const size = 1 << degree;
  function product(left, right) {
    let answer = 0;
    for (; right; right >>= 1) {
      if (right & 1) answer ^= left;
      left <<= 1;
      if (left & size) left ^= modulus;
    }
    return answer;
  }
  function frobenius(x, steps) {
    for (let i = 0; i < steps; i++) x = product(x, x);
    return x;
  }
  return { size, product, frobenius };
}

for (const [degree, modulus, tower] of [
  [5, 0x25, [1]],
  [6, 0x43, [2]],
  [9, 0x211, [1, 3]],
  [10, 0x409, [2]],
  [12, 0x1009, [4]],
]) {
  const { size, product, frobenius } = field(degree, modulus);
  const elements = [...Array(size).keys()];
  // Reject a modulus with any monic factor of degree at most half its degree.
  for (let i = 1; i <= Math.floor(degree / 2); i++) {
    for (let factor = 1 << i; factor < 2 << i; factor++) {
      let remainder = modulus;
      for (let bit = degree; bit >= i; bit--) {
        if (remainder & (1 << bit)) remainder ^= factor << (bit - i);
      }
      if (!remainder) throw Error("reducible modulus");
    }
  }
  for (const baseDegree of tower) {
    const relativeDegree = degree / baseDegree;
    function trace(x) {
      let result = 0;
      for (let i = 0; i < relativeDegree; i++) {
        result ^= x;
        x = frobenius(x, baseDegree);
      }
      return result;
    }
    function star(x, y) {
      const cross = product(x, trace(y)) ^ product(y, trace(x));
      return product(x, y) ^ product(cross, cross);
    }
    const inBase = elements.filter(x => frobenius(x, baseDegree) === x);
    const inverseOne = new Map(elements.map(x => [star(1, x), x]));
    if (inverseOne.size !== size || inBase.length !== 1 << baseDegree) {
      throw Error("invalid slope or subfield");
    }
    for (const x of inBase) for (const y of inBase) {
      if (star(x, y) !== product(x, y)) throw Error("wrong subfield product");
    }
    const kernel = elements.filter(x => x && !trace(x));
    let pairs = 0;
    let witness;
    for (const y of kernel) {
      const choices = kernel.filter(x => !trace(product(x, y)));
      const [m, n] = choices;
      if (!n) throw Error("trace intersection too small");
      const left = star(m, inverseOne.get(product(n, y)));
      const right = star(n, inverseOne.get(product(m, y)));
      if (left === right) throw Error("normalized slopes commute");
      pairs++;
      witness ??= { y, m, n, left, right };
    }
    console.log(JSON.stringify({ degree, baseDegree, relativeDegree, pairs, witness }));
  }
}
