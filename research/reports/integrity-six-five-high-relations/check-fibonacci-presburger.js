// Exact replay for marked matching corridors and Fibonacci count signs.
const assert = require("node:assert/strict");
const Z = [0n, 0n], ONE = [1n, 0n], PHI = [0n, 1n], PSI = [1n, -1n];
const BETA = [1n, 1n];
const add = ([a,b], [c,d]) => [a+c,b+d];
const neg = ([a,b]) => [-a,-b];
const mul = ([a,b], [c,d]) => [a*c+b*d,a*d+b*c+b*d];
const abs = x => x < 0n ? -x : x;
const sgn = x => Number(x > 0n) - Number(x < 0n);
function sign([a,b]) {
  const x = 2n*a+b;
  if (sgn(x) === sgn(b) || x === 0n || b === 0n) return sgn(x || b);
  return sgn(x) * sgn(x*x-5n*b*b);
}
function power(x,n) {
  let out = ONE;
  for (; n > 0; n = Math.floor(n/2), x = mul(x,x)) if (n%2) out = mul(out,x);
  return out;
}
function compactSign(terms) {
  const sorted = terms.slice().sort(([a],[b]) => a-b);
  let conjugateBound = 0n, valueBound = 0n;
  for (const [, [a,b]] of sorted) {
    conjugateBound += abs(a)+abs(b);
    valueBound += abs(a)+2n*abs(b);
  }
  let bigGap = 1;
  while ((1n << BigInt(bigGap)) <= valueBound*conjugateBound) ++bigGap;
  let acc = Z, prev = sorted[0]?.[0] ?? 0;
  for (const [e,c] of sorted) {
    const d = e-prev;
    if (d >= bigGap && sign(acc)) return sign(acc);
    acc = add(d >= bigGap ? Z : mul(acc,power(BETA,d)),c);
    prev = e;
  }
  return sign(acc);
}
const fib = [0n,1n];
for (let n=2;n<=1400;n++) fib[n]=fib[n-1]+fib[n-2];
function expand(out, lens, removed, weight, i=0, exponent=0, coeff=ONE) {
  if (i===lens.length) {
    const c=mul(coeff,[weight,0n]);
    out.set(exponent,add(out.get(exponent) ?? Z,c));
    return;
  }
  const h=1-removed[i];
  const phiInv=[-1n,1n], psiInv=[0n,-1n];
  const a=h<0 ? phiInv : power(PHI,h);
  const b=h<0 ? psiInv : power(PSI,h);
  expand(out,lens,removed,weight,i+1,exponent,mul(coeff,a));
  expand(out,lens,removed,weight,i+1,exponent+lens[i],
         mul(coeff,lens[i]%2 ? b : neg(b)));
}
let seed=987654321;
function rand(n) {
  seed=(Math.imul(1664525,seed)+1013904223)>>>0;
  return (seed>>>8)%n;
}
for (let t=0;t<2400;t++) {
  const lens=Array.from({length:1+rand(5)},()=>1+rand(180));
  let count=0n;
  const terms=new Map();
  for (let j=0;j<1+rand(10);j++) {
    const removed=lens.map(r=>rand(Math.min(r,2)+1));
    const w=BigInt(rand(19)-9);
    count+=removed.reduce((x,d,i)=>x*fib[lens[i]+1-d],w);
    expand(terms,lens,removed,w);
  }
  assert.equal(compactSign([...terms]),sgn(count));
}
for (let e=2;e<120;e++) {
  const cancelling=[[e,ONE],[e+1,neg(BETA)]];
  assert.equal(compactSign(cancelling),0);
  for (const signWanted of [-1n,1n])
    assert.equal(compactSign([...cancelling,[e+1000,[signWanted,0n]]]),Number(signWanted));
}
function literal(input, edges, queries, capPred) {
  const n=input.length, full=(1<<n)-1;
  const pred=input.map((group,b)=>input.reduce((p,a,i)=>
    p+(i<b && (group!==a || group%2===1 || ((capPred[b]>>i)&1)) && !edges.has(aKey(i,b)) ? 1<<i : 0),0));
  for(let b=0;b<n;b++) for(let a=0;a<b;a++)
    if((pred[b]>>a)&1) assert.equal(pred[b]&pred[a],pred[a]);
  const dp=new Map();
  function f(mask) {
    if(mask===full) return [1n,0n,0n,0n];
    if(dp.has(mask)) return dp.get(mask);
    const ans=[0n,0n,0n,0n];
    for(let b=0;b<n;b++) if(!((mask>>b)&1) && (mask&pred[b])===pred[b]) {
      let bits=0;
      for(let j=0;j<queries.length;j++) {
        const [x,y]=queries[j];
        if(b===x && !((mask>>y)&1)) bits|=1<<j;
      }
      const tail=f(mask|(1<<b));
      for(let j=0;j<4;j++) ans[j|bits]+=tail[j];
    }
    dp.set(mask,ans);
    return ans;
  }
  return f(0);
}
const aKey=(x,y)=>x*32+y;
function permutations(xs) {
  if(xs.length===0) return [[]];
  return xs.flatMap((x,i)=>permutations(xs.filter((_,j)=>i!==j)).map(t=>[x,...t]));
}
let checked=0;
for (let t=0;t<360;t++) {
  const sizes=[1+rand(3),1+rand(7),1+rand(3),1+rand(7),1+rand(3)];
  const input=sizes.flatMap((s,g)=>Array(s).fill(g));
  const groups=sizes.map((_,g)=>input.flatMap((h,i)=>g===h?[i]:[]));
  const capPred=input.map(()=>0);
  for(const g of [0,2,4])for(const j of groups[g])for(const i of groups[g])if(i<j&&rand(3)===0)capPred[j]|=(1<<i)|capPred[i];
  const internal=[1,3].flatMap(g=>groups[g].slice(1).map((x,i)=>[groups[g][i],x]));
  const bridges=[];
  for(let g=0;g<4;g++) if(rand(5)) {
    const a=groups[g], b=groups[g+1];
    const max=a.filter(i=>!a.some(j=>capPred[j]&(1<<i))), min=b.filter(i=>capPred[i]===0);
    bridges.push([g%2?a.at(-1):max[rand(max.length)],g%2?min[rand(min.length)]:b[0]]);
  }
  const candidates=[...internal,...bridges,...[0,2,4].flatMap(g=>
    groups[g].flatMap((x,i)=>groups[g].slice(i+1).map(y=>[x,y])))];
  if(!candidates.length) continue;
  const queries=Array.from({length:2},()=>{const e=candidates[rand(candidates.length)];return rand(2)?e:e.slice().reverse();});
  const cut=new Set(queries.map(([x,y])=>aKey(Math.min(x,y),Math.max(x,y))));
  const splitEdges=internal.filter(([x,y])=>cut.has(aKey(x,y)));
  const nominated=[...bridges,...splitEdges];
  const blocks=[];
  for(const g of [1,3]) {
    let block=[];
    for(const v of groups[g]) {
      block.push(v);
      if(v===groups[g].at(-1)||cut.has(aKey(v,v+1))) { blocks.push(block); block=[]; }
    }
  }
  const cells=[0n,0n,0n,0n];
  const ext=g=>permutations(groups[g]).filter(xs=>xs.every((v,i)=>xs.slice(i).every(w=>!(capPred[v]&(1<<w)))));
  for(const a of ext(0)) for(const b of ext(2))
  for(const c of ext(4)) for(let mask=0;mask<(1<<nominated.length);mask++) {
    const order=[a,null,b,null,c];
    const chosen=new Set(), used=new Set();
    let valid=true;
    for(let k=0;k<nominated.length;k++) if((mask>>k)&1) {
      const [x,y]=nominated[k];
      if(used.has(x)||used.has(y)||(order[input[x]] && order[input[x]].at(-1)!==x)
        ||(order[input[y]] && order[input[y]][0]!==y)) {valid=false;break;}
      used.add(x);used.add(y);chosen.add(aKey(x,y));
    }
    if(!valid) continue;
    let cell=0;
    for(let j=0;j<queries.length;j++) {
      const [x,y]=queries[j];
      const cap=input[x]===input[y]&&order[input[x]];
      const before=cap ? cap.indexOf(x)<cap.indexOf(y)
        : (x<y)!==chosen.has(aKey(Math.min(x,y),Math.max(x,y)));
      if(before) cell|=1<<j;
    }
    cells[cell]+=blocks.reduce((w,block)=>w*fib[1+block.filter(x=>!used.has(x)).length],1n);
  }
  const expected=literal(input,new Set([...internal,...bridges].map(([x,y])=>aKey(x,y))),queries,capPred);
  assert.deepEqual(cells,expected);checked++;
}
console.log({signedForms:2400,cancellation:354,literalTwoCorridor:checked});
