'use strict';
const assert = require('node:assert/strict');

// Outsider y may appear at any inclusive gap lo..hi in 0..n; pre is its predecessor mask.
function batch(n, rows) {
  const r = rows.length;
  if (!Number.isSafeInteger(r) || r > 18) throw new RangeError('replay mask limit: 18');
  const D = 1 << r, full = D - 1;
  const zero = () => Array(D).fill(0n);
  const unit = i => { const a=zero(); a[i]=1n; return a; };
  const cuts = new Set([0n,n+1n]);
  const pairs = Array.from({length:r}, () => Array(r).fill(0n));
  for (const {lo,hi} of rows) {
    if(lo>hi) return {count:0n,pairs};
    if(lo<0n || hi>n) throw new RangeError('invalid gap');
    cuts.add(lo); cuts.add(hi+1n);
  }
  const ends = [...cuts].sort((a,b)=>a<b?-1:a>b?1:0);
  const blocks = ends.slice(0,-1).map((lo,i)=>{
    const active = rows.map((row,y)=>({row,y})).filter(({row})=>row.lo<=lo&&lo<=row.hi);
    const len=ends[i+1]-lo, coeff=[1n];
    for(let d=1;d<=r;d++) coeff.push(coeff[d-1]*(len+BigInt(d-1))/BigInt(d));
    return {active,coeff};
  });
  function edges({active}, visit) {
    for (let i=0;i<D;i++) for (const {row,y} of active) {
      const bit=1<<y;
      if (!(i&bit) && (row.pre&i)===row.pre) visit(i,i|bit,y);
    }
  }
  function powers(v,b,reverse) {
    const p=[v];
    for(let d=1;d<=r;d++){
      const w=zero(), u=p[d-1];
      if(reverse) edges(b,(i,j)=>w[i]+=u[j]); else edges(b,(i,j)=>w[j]+=u[i]);
      p.push(w);
    }
    return p;
  }
  function weighted(p, coeff) {
    return Array.from({length:D},(_,i)=>p.reduce((sum,v,d)=>sum+coeff[d]*v[i],0n));
  }
  const prefix=[unit(0)];
  for(const block of blocks) prefix.push(weighted(powers(prefix.at(-1),block,false),block.coeff));
  let suffix=unit(full);
  for(let k=blocks.length-1;k>=0;k--){
    const b=blocks[k], f=powers(prefix[k],b,false), g=powers(suffix,b,true);
    const h=Array.from({length:r},(_,a)=>Array.from({length:D},(_,j)=>{
      let z=0n; for(let d=0;d<r-a;d++) z+=b.coeff[a+d+1]*g[d][j]; return z;
    }));
    edges(b,(i,j,y)=>{
      let e=0n; for(let a=0;a<r;a++) e+=f[a][i]*h[a][j];
      for(let x=0;x<r;x++) if(i&(1<<x)) pairs[x][y]+=e;
    });
    suffix=weighted(g,b.coeff);
  }
  assert.equal(suffix[0],prefix.at(-1)[full]);
  return {count:suffix[0],pairs};
}

// Independent literal enumeration walks chain and outsider vertices, not block powers.
function literal(n, rows) {
  const r=rows.length, full=(1<<r)-1, order=[];
  let count=0n;
  const pairs=Array.from({length:r},()=>Array(r).fill(0n));
  function run(i,k) {
    if (i===full && k===n) {
      count++;
      for(let a=0;a<r;a++)for(let b=a+1;b<r;b++)pairs[order[a]][order[b]]++;
      return;
    }
    if(k<n) run(i,k+1n);
    for (let y=0;y<r;y++) {
      const {lo,hi,pre}=rows[y], bit=2**y;
      if(i&bit || k<lo || k>hi) continue;
      let allowed=true;
      for(let x=0;x<r;x++) if((pre>>x&1) && !order.includes(x)) allowed=false;
      if(!allowed) continue;
      order.push(y); run(i|bit,k); order.pop();
    }
  }
  run(0,0n); return {count,pairs};
}

let state=71954021;
function pick(m){state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%m;}
let zero=0, ordered=0;
for(let k=0;k<900;k++) {
  const r=1+pick(6), n=BigInt(pick(8)), rows=[];
  for(let y=0;y<r;y++){
    const a=BigInt(pick(Number(n)+1)), b=BigInt(pick(Number(n)+1));
    let pre=0; for(let x=0;x<y;x++)if(pick(4)===0)pre|=1<<x;
    rows.push({lo:a<b?a:b,hi:a<b?b:a,pre});
  }
  const a=batch(n,rows), b=literal(n,rows);
  assert.deepEqual(a,b);
  zero+=Number(a.count===0n); ordered+=r*(r-1);
  for(let x=0;x<r;x++)for(let y=x+1;y<r;y++) assert.equal(a.pairs[x][y]+a.pairs[y][x],a.count);
}
for(const [n,rows,expected] of [
  [0n,[],1n],
  [0n,[{lo:0n,hi:0n,pre:2},{lo:0n,hi:0n,pre:1}],0n],
  [1n,[{lo:1n,hi:1n,pre:0},{lo:0n,hi:0n,pre:1}],0n],
  [1n,[{lo:1n,hi:0n,pre:0}],0n]
]) {
  const a=batch(n,rows); assert.deepEqual(a,literal(n,rows)); assert.equal(a.count,expected);
}
const big=10n**30n, rows=Array.from({length:8},()=>({lo:0n,hi:big,pre:0}));
const giant=batch(big,rows);
let expected=1n;for(let j=1n;j<=8n;j++)expected*=big+j;
assert.equal(giant.count,expected);
for(let x=0;x<8;x++)for(let y=0;y<8;y++)if(x!==y)assert.equal(giant.pairs[x][y]*2n,expected);
console.log(JSON.stringify({seed:71954021, profiles:900,zero,ordered, explicitEdgeCases:4,giantDigits:String(expected).length,giantOrdered:56}));
