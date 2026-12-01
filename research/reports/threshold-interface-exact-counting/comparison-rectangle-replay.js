"use strict";
const assert = require("node:assert/strict");
const range=n=>Array.from({length:n},(_,i)=>i);
let seed=0x4f1ad341;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>9)%n;}
function pairCounts(initial,tree,nQueries) {
  const totals=Array(nQueries).fill(0);
  let volume=0, calls=0, crossWithBoth=0, ties=0;
  function visit(records,node) {
    if(!records.length)return;
    volume+=records.length;calls++;
    const nData=records.filter(r=>!r.query).length;
    if(!nData || nData===records.length)return;
    if(typeof node==="boolean"){
      if(node)for(const r of records)if(r.query)totals[r.id]+=nData;
      return;
    }
    const i=node.coord;
    records=records.slice().sort((r,s)=>r.v[i]<s.v[i]?-1:r.v[i]>s.v[i]?1:Number(r.query)-Number(s.query));
    const middle=records.length>>1, low=records.slice(0,middle), high=records.slice(middle);
    for(let j=1;j<records.length;j++)if(records[j].v[i]===records[j-1].v[i])ties++;
    const lD=low.filter(r=>!r.query), lQ=low.filter(r=>r.query);
    const hD=high.filter(r=>!r.query), hQ=high.filter(r=>r.query);
    if(lD.length&&hQ.length&&hD.length&&lQ.length)crossWithBoth++;
    visit(low,node); visit(high,node);
    if(lD.length&&hQ.length)visit(lD.concat(hQ),node.yes);
    if(hD.length&&lQ.length)visit(hD.concat(lQ),node.no);
  }
  visit(initial,tree);
  return {totals,volume,calls,crossWithBoth,ties};
}
function choose(n,k){let p=1;for(let i=1;i<=k;i++)p=p*(n-i+1)/i;return p;}
function randomTree(coords,d) {
  if(d===0||coords.length===0||rand(13)===0)return rand(2)===1;
  const i=coords[rand(coords.length)], rest=coords.filter(j=>j!==i);
  return {coord:i,yes:randomTree(rest,d-1),no:randomTree(rest,d-1)};
}
function evalTree(n,x){
  while(typeof n!=="boolean") n=x[n.coord]?n.yes:n.no;
  return n;
}
function dot(weights,mask){return weights.reduce((s,w,i)=>s+(((mask>>i)&1)?w:0n),0n);}
const totals={cases:0,rows:0,pairs:0,recordVolume:0,rectangles:0,crossWithBoth:0,ties:0};
for(let t=0;t<620;t++){
  const a=rand(6), b=rand(6), d=rand(8);
  const gates=range(d).map(()=>({
    A:range(a).map(()=>BigInt(rand(11)-5)*(t%10===0?(1n<<125n)+3n:1n)),
    B:range(b).map(()=>BigInt(rand(11)-5)),
    theta:BigInt(rand(11)-5)
  }));
  const queries=range(1<<a).map((x,id)=>({query:true,id,v:gates.map(g=>dot(g.A,x)-g.theta)}));
  const data=range(1<<b).map(y=>({query:false,v:gates.map(g=>-dot(g.B,y))}));
  const tree=randomTree(range(d),d);
  const expected=queries.map((q,x)=>data.filter((r,y)=>evalTree(tree,gates.map(g=>
    dot(g.A,x)+dot(g.B,y)>=g.theta))).length);
  const res=pairCounts(data.concat(queries),tree,queries.length);
  const N=data.length+queries.length,L=Math.ceil(Math.log2(N));
  assert.deepEqual(res.totals,expected);
  assert.ok(res.volume <= N*(L+d+1)*choose(L+d,d)+1e-6);
  totals.recordVolume+=res.volume;totals.rectangles+=res.calls;
  totals.ties+=res.ties;totals.crossWithBoth+=res.crossWithBoth;
  totals.cases++;totals.rows+=queries.length;totals.pairs+=queries.length*data.length;
}
console.log(JSON.stringify(totals));
