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

// Single exact index for all exception-vs-chain rank marginals.
function index(n, ranges, pred) {
  const k = ranges.length, size = 1 << k, full = size - 1;
  if (ranges.some(([l,u])=>l>u)) return {total:0n, rank:()=>0n, before:()=>0n};
  const b=[...new Set([0n,n+1n,...ranges.flatMap(([l,u])=>[l,u+1n])])];
  b.sort((x,y)=>x<y?-1:x>y?1:0);
  const pop=Array(size).fill(0), ideal=Array(size).fill(true), first=Array(size).fill(0);
  const orders=Array(size).fill(0n);orders[0]=1n;
  for(let s=1;s<size;s++){
    pop[s]=1+pop[s&(s-1)];
    for(let x=0;x<k;x++)if(s>>x&1){
      if((pred[x]&s)!==pred[x])ideal[s]=false;
      if(!(pred[x]&s)) { first[s]|=1<<x;orders[s]+=orders[s^(1<<x)]; }
    }
  }
  const zero=()=>Array(size).fill(0n), poly=()=>Array(k+1).fill(0n);
  function stars(m){
    const a=[1n];for(let j=1;j<=k;j++)a[j]=a[j-1]*(m+BigInt(j-1))/BigInt(j);
    return a;
  }
  const ek=Array.from({length:k},(_,x)=>{
    const E=Array.from({length:size},poly), bit=1<<x;
    for(let s=1;s<size;s++)if(s&bit){
      if(first[s]&bit)E[s][1]=orders[s^bit];
      let candidates=first[s]&~bit;
      for(;candidates;candidates&=candidates-1){
        const ss=s^(candidates&-candidates);
        for(let d=2;d<=pop[s];d++)E[s][d]+=E[ss][d-1];
      }
    }
    return E;
  });
  const before=Array.from({length:k},()=>poly());
  const pair=Array.from({length:k},(_,x)=>Array.from({length:k},(_,y)=>{
    if(y<=x)return null;
    const E=zero(), a=1<<x,b=1<<y;
    for(let s=1;s<size;s++)if((s&(a|b))===(a|b)){
      if(first[s]&a)E[s]=orders[s^a];
      let candidates=first[s]&~(a|b);
      for(;candidates;candidates&=candidates-1)E[s]+=E[s^(candidates&-candidates)];
    }
    return E;
  }));
  const bands=[];
  for(let t=0;t+1<b.length;t++){
    const m=b[t+1]-b[t], C=stars(m);
    let active=0;
    for(let x=0;x<k;x++)if(ranges[x][0]<=b[t]&&b[t]<=ranges[x][1])active|=1<<x;
    const W=orders.map((e,s)=>(s&~active)?0n:e*C[pop[s]]);
    bands.push({a:b[t],m,active,C,W});
  }
  let f=zero();f[0]=1n;
  for(const t of bands){
    t.F=f;f=subsetConvolution(k,f,t.W,pop).map((z,s)=>ideal[s]?z:0n);
  }
  const total=f[full];
  let g=zero();g[full]=1n;
  for(let i=bands.length-1;i>=0;i--){
    const t=bands[i], H=g.map((_,s)=>g[full^s]);
    const V=subsetConvolution(k,t.F,H,pop);
    const later=Array.from({length:k},(_,y)=>{
      const HY=H.map((v,s)=>s>>y&1?v:0n);
      return subsetConvolution(k,t.F,HY,pop);
    });
    const back=subsetConvolution(k,H,t.W,pop);
    g=back.map((_,s)=>ideal[s]?back[full^s]:0n);
    t.coef=Array.from({length:k},()=>Array.from({length:k+1},poly));
    for(let s=t.active;;s=(s-1)&t.active){
      const v=V[full^s];
      if(v)for(let x=0;x<k;x++)if(s>>x&1)
        for(let d=1;d<=pop[s];d++)t.coef[x][pop[s]][d]+=v*ek[x][s][d];
      for(let x=0;x<k;x++)if(s>>x&1)for(let y=x+1;y<k;y++){
        const w=s>>y&1 ? v*pair[x][y][s] : later[y][full^s]*orders[s];
        before[x][y]+=w*t.C[pop[s]];
      }
      if(!s)break;
    }
  }
  if(g[0]!==total)throw Error("forward/backward");
  const sums=Array(k).fill(0n);
  for(const t of bands){
    t.base=sums.slice();
    for(let x=0;x<k;x++)
      for(let d=1;d<=k;d++)for(let h=1;h<=d;h++)sums[x]+=t.coef[x][d][h]*t.C[d];
  }
  if(sums.some(x=>x!==total))throw Error("partition");
  function rank(x,j){
    if(j<=0n)return 0n;
    if(j>=n+1n)return total;
    let lo=0,hi=bands.length;
    while(lo+1<hi){const mid=(lo+hi)>>1;if(b[mid]<=j)lo=mid;else hi=mid;}
    const t=bands[lo], left=stars(j-t.a), right=stars(t.m-(j-t.a));
    let ans=t.base[x];
    for(let d=1;d<=k;d++){
      let z=0n;
      for(let h=d;h>=1;h--){
        z+=left[h]*right[d-h];
        ans+=t.coef[x][d][h]*z;
      }
    }
    return ans;
  }
  return {total, rank, before:(x,y)=>x<y?before[x][y]:total-before[y][x]};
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
    const I = index(n, ranges, pred);
    const total = I.total;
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
        const num=I.before(x,y);
        if(num!==count(n, ranges, forced))throw Error("pair index discrepancy");
        consider(num, [x, y]);
      }
      // Ranks 0 and n+1 are sentinels with counts 0 and total.
      let lo = 0n, hi = n + 1n;
      let lowCount = 0n, highCount = total;
      while (hi - lo > 1n) {
        const mid = (lo + hi) / 2n;
        const num = I.rank(x, mid);
        if(num!==marginal(n, ranges, pred, x, mid))throw Error("huge index query");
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
      const I = index(BigInt(n),ranges,pred);
      if(I.total!==ref.total)throw Error("index total");
      if (got.total !== ref.total || got.score !== ref.maximum) throw Error("count or optimum");
      for (let x = 0; x < k; x++) {
        for (let y = x + 1; y < k; y++) {
          const forced = pred.slice();
          forced[y] |= 1 << x;
          if (I.before(x,y) !== ref.counts[x][y] || count(BigInt(n), ranges, forced) !== ref.counts[x][y]) throw Error("exception marginal");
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

