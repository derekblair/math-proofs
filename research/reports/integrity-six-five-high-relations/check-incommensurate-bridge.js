// Exact counts for two periodic bridge templates with incommensurable decay.
const assert = require("node:assert/strict");
const A = [0, 0, 0], B = [0, 0, 1, 1, 15, 3];
const GOLD = [0, 1, 0], BALANCE = [0, 0, 1, 5, 3, 1];
function matrix(pred, x, z, queries = []) {
  const out = Array.from({length: 1 << queries.length}, () => [0n, 0n, 0n, 0n]);
  function visit(mask, order) {
    if (order.length === pred.length) {
      const cell = queries.reduce((c, [a, b]) =>
        2*c + Number(order.indexOf(a) < order.indexOf(b)), 0);
      const first = order[0] === x, last = order.at(-1) === z;
      [true, first, last, first && last].forEach((ok, i) => {
        if (ok) out[cell][i]++;
      });
      return;
    }
    for (let j = 0; j < pred.length; j++) {
      if (!(mask >> j & 1) && (mask & pred[j]) === pred[j])
        visit(mask | (1 << j), [...order, j]);
    }
  }
  visit(0, []);
  return out;
}
const mA = matrix(A, 0, 0)[0], mB = matrix(B, 1, 5)[0];
assert.deepEqual(mA, [6n, 2n, 2n, 0n]);
assert.deepEqual(mB, [26n, 8n, 8n, 2n]);
const g = matrix(GOLD, 2, 2, [[0, 2], [1, 2]]);
const b = matrix(BALANCE, 1, 4, [[1, 0]]);
assert.deepEqual(g, [[1n, 1n, 0n, 0n], [0n, 0n, 0n, 0n],
                    [1n, 0n, 0n, 0n], [1n, 0n, 1n, 0n]]);
assert.deepEqual(b[1], [12n, 12n, 3n, 3n]);
const series = ([E,a,c,d], N) => {
  const arr = [[1n, 0n]];
  for (let i = 0; i < 2*N; i++) {
    const [x, y] = arr.at(-1);
    arr.push([E*x+a*y, c*x+d*y]);
  }
  return arr.filter((_,i) => i%2 === 0);
};
const local = ([W,X],[Y,Z],[t,s,u,v]) => W*Y*t+X*Y*s+W*Z*u+X*Z*v;
function literal(blocks, center, queries) {
  const preds = [], origin = [];
  let prior = 0n;
  for (let k = 0; k < blocks.length; k++) {
    const {pred, x, z} = blocks[k];
    const off = preds.length;
    origin.push(off);
    for (let i = 0; i < pred.length; i++) {
      let rel = prior | (BigInt(pred[i]) << BigInt(off));
      if (k && i === x) rel ^= 1n << BigInt(origin[k-1]+blocks[k-1].z);
      preds.push(rel);
    }
    prior = (1n << BigInt(preds.length))-1n;
  }
  assert(preds.every((p,j) => preds.slice(0,j).every((q,i) =>
    !(p >> BigInt(i) & 1n) || (p & q) === q)));
  const incDegrees = preds.map((p,i) => preds.filter((q,j) =>
    i !== j && !(p >> BigInt(j) & 1n) && !(q >> BigInt(i) & 1n)).length);
  assert(Math.max(...incDegrees) <= 5);
  const marks = queries.map(([x,y]) => [x+origin[center], y+origin[center]]);
  const cells = 1 << marks.length;
  const memo = new Map();
  function visit(mask) {
    if (mask === prior) return [1n, ...Array(cells-1).fill(0n)];
    if (memo.has(mask)) return memo.get(mask);
    const out = Array(cells).fill(0n);
    for (let i = 0; i < preds.length; i++) {
      const bit = 1n << BigInt(i);
      if (mask & bit || (mask & preds[i]) !== preds[i]) continue;
      let flag = 0;
      for (const [x,y] of marks) flag = 2*flag +
        Number(x === i && !(mask >> BigInt(y) & 1n));
      visit(mask | bit).forEach((n,c) => {out[c|flag] += n;});
    }
    memo.set(mask,out);
    return out;
  }
  return visit(0n);
}
const left = series(mA, 160), right = series(mB, 160);
const betaA = (11+3*Math.sqrt(13))/2;
const betaB = (7+2*Math.sqrt(13))**2/3;
const slope = Math.log(betaA)/Math.log(betaB);
function radicalSign(a,b) {
  if (!a) return b > 0n ? 1 : b < 0n ? -1 : 0;
  if (!b || (a>0n)===(b>0n)) return a>0n ? 1 : -1;
  return (a>0n ? 1 : -1)*(a*a>13n*b*b ? 1 : -1);
}
function powers(a,b,d) {
  const out=[[1n,0n,1n]];
  for(let i=1;i<=160;i++){
    const [x,y,z]=out.at(-1);
    out.push([a*x+13n*b*y,b*x+a*y,d*z]);
  }
  return out;
}
const powerA=powers(11n,3n,2n), powerB=powers(101n,28n,3n);
for (let m=1; m<=160; m++) for (let n=1; n<=160; n++) {
  const [W,X]=left[m], [Y,Z]=right[n];
  const G=g.map(cell=>local(left[m],right[n],cell));
  const T=G.reduce((v,w)=>v+w,0n);
  const slacks=G.map((v,i)=>T-2n*v-G[i^1]);
  assert.equal(slacks[3], X*Y-W*Z);
  const [aa,ab,ad]=powerA[m], [ba,bb,bd]=powerB[n];
  const order=radicalSign(aa*bd-ba*ad,ab*bd-bb*ad);
  assert(order!==0);
  assert.equal(slacks.every(v=>v>=0n), order>0);
  const c0=local(left[m],right[n],b[0]), c1=local(left[m],right[n],b[1]);
  assert.equal(2n*c1-c0, 6n*(-W*Y+4n*X*Y-W*Z+X*Z));
  assert(c1<=2n*c0);
  const isBalanced=2n*c1>=c0;
  if(isBalanced)assert(order>0);
  const d2=ad*ad, e2=bd*bd, pa=aa*aa+13n*ab*ab, qa=2n*aa*ab, pb=ba*ba+13n*bb*bb, qb=2n*ba*bb;
  // r_B/r_A = beta_A^(2m)/beta_B^(2n). A ratio >=8 is sufficient.
  if(radicalSign(pa*e2-8n*pb*d2,qa*e2-8n*qb*d2)>=0)assert(isBalanced);
}
for(let m=1;m<=3;m++) for(let n=1;n<=3;n++) {
  for (const [pred,x,z,Q,C] of [[GOLD,2,2,[[0,2],[1,2]],g],
                                  [BALANCE,1,4,[[1,0]],b]]) {
    const blocks=[...Array(2*m).fill({pred:A,x:0,z:0}),{pred,x,z},
                  ...Array(2*n).fill({pred:B,x:1,z:5})];
    assert.deepEqual(literal(blocks,2*m,Q), C.map(c=>local(left[m],right[n],c)));
  }
}
console.log("25600 exact transfer profiles for each threshold, 18 literal poset checks, slope", slope);
