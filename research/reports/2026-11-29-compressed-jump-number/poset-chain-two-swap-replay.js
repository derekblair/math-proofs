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


  function choose(n,k) {
    if (k < 0 || k > n) return 0n;
    let value = 1n;
    for (let i = 1; i <= Math.min(k,n-k); i++) value = value * BigInt(n-i+1) / BigInt(i);
    return value;
  }

  function certifyPolynomial() {
    const main = new Map([[0,1n]]);
    const v = new Map([[1,1n]]), z = new Map([[16,1n]]);
    const constant = n => new Map([[0,BigInt(n)]]);
    function add(...ps) {
      const m = new Map();
      for (const p of ps) for (const [e,c] of p) m.set(e,(m.get(e) ?? 0n)+c);
      return m;
    }
    function multiply(...ps) {
      return ps.reduce((x,y) => {
        const m = new Map();
        for (const [i,c] of x) for (const [j,d] of y) m.set(i+j,(m.get(i+j) ?? 0n)+c*d);
        return m;
      },main);
    }
    const a = add(v,constant(2)), b = add(a,z,constant(1));
    const D = add(a,b), D1=add(D,constant(-1)), D2=add(D,constant(-2)), D3=add(D,constant(-3));
    const Q = multiply(D,D1,D2,D3);
    const numerator = add(Q,multiply(constant(-2),a,b,D2,D3),
      multiply(constant(2),a,add(a,constant(-1)),b,add(b,constant(-1))));
    const margin = add(multiply(add(D,constant(1)),Q),multiply(constant(-3),add(a,constant(1)),numerator));
    if (margin.get(0)!==72n || [...margin.values()].some(c=>c<0n)) throw Error("polynomial certificate");
    return [...margin.values()].filter(c=>c>0n).length;
  }

  let atoms = 0;
  for (let s=2;s<=18;s++) for (let m=Math.max(4,s+1);m<=25;m++) {
    const a=BigInt(s-1), b=BigInt(m-1), D=a+b;
    const Q=D*(D-1n)*(D-2n)*(D-3n);
    const bound=Q-2n*a*b*(D-2n)*(D-3n)+2n*a*(a-1n)*b*(b-1n);
    const denom=choose(m+s-1,s);
    for (let g=1;g<m-1;g++) for(let j=1;j<=s;j++) {
      const before=g+j-1,after=m+s-2-before;
      const num=choose(before,j-1)*choose(after,s-j);
      if(3n*num>=denom) throw Error("interior atom");
      if(before>=2 && after>=2 && num*(D+1n)*Q>denom*BigInt(s)*bound) throw Error("two-pair bound");
      atoms++;
    }
  }

  let seed=91217;
  function random(n) {
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    return (seed>>>8)%n;
  }
  let fixtures=0, labels=0;
  for (let k=1;k<=7;k++) for(let trial=0;trial<65;trial++){
    const n=random(7);
    const ranges=Array.from({length:k},()=>{
      const i=random(n+1),j=random(n+1);
      return [BigInt(Math.min(i,j)),BigInt(Math.max(i,j))];
    });
    const pred=Array.from({length:k},(_,j)=>random(1<<j));
    if(count(BigInt(n),ranges,pred)===0n) continue;
    const d=BigInt(Math.max(4,k+1)), N=d*BigInt(n+1)-1n;
    const stretched=ranges.map(([l,u])=>[d*l,d*(u+1n)-1n]);
    const total=count(N,stretched,pred);
    for(let x=0;x<k;x++){
      if(3n*medianPair(N,stretched,pred,x,total).best<=total) throw Error("strict stretch");
      labels++;
    }
    fixtures++;
  }
  for(let k=1;k<=2;k++){
    const ranges=Array.from({length:k},()=>[0n,2n]);
    const pred=Array(k).fill(0);
    const total=count(2n,ranges,pred);
    if(3n*medianPair(2n,ranges,pred,0,total).best!==total) throw Error("sharp control");
  }

  const orderedTwo=count(1n,[[0n,1n],[0n,1n]],[0,1]);
  if(orderedTwo!==3n || medianPair(1n,[[0n,1n],[0n,1n]],[0,1],0,orderedTwo).best!==1n) throw Error("two exceptions, d=2");
  for(let slots=2;slots<=40;slots+=2){
   const n=BigInt(slots+4), ranges=[[3n,BigInt(slots+2)]];
   const e=count(n,ranges,[0]);
   if(2n*medianPair(n,ranges,[0],0,e).best!==e) throw Error("singleton even width");
  }

  return {extraControls:21,positivePolynomialTerms:certifyPolynomial(),atoms,fixtures,labels,sharpControls:2};
}

console.log(replay());
