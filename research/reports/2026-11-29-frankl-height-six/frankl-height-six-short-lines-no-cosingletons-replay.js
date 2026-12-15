"use strict";
const assert=require("node:assert/strict");
const size=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
const incl=(x,y)=>(x&y)===y;
const results={families:0,missingCoatoms:0,pairs:0,lightPairFloors:0,rankFourCompression:0,maximalPairs:0};
function audit(n,s){
  const U=(1<<n)-1,S=[...s].sort((a,b)=>a-b),M=S.length;
  const V=Array.from({length:n},(_,i)=>1<<i),r=new Map();
  assert(s.has(0)&&!s.has(U));
  for(const a of S)for(const b of S)assert(s.has(a&b));
  for(const a of S){
    let k=0;for(const b of S){if(b>=a)break;if(incl(a,b))k=Math.max(k,r.get(b)+1);}
    if(k>5)return;
    r.set(a,k);
  }
  const hull=A=>{
    const arr=S.filter(x=>incl(x,A));
    return {p:arr.length?arr.reduce((x,y)=>x&y):null,g:arr.length};
  };
  const P=V.map(v=>hull(v).p);
  if(P.includes(null)||new Set(P).size!==n)return;
  assert(S.every(x=>r.get(x)!==1||size(x)===1));
  const d=V.map(v=>P.filter(x=>incl(x,v)).length);
  assert.equal(d.reduce((a,b)=>a+b),P.reduce((a,b)=>a+size(b),0));
  const maxima=V.map((v,i)=>i).filter(i=>d[i]===1);
  const maxPairs=maxima.flatMap((i,j)=>maxima.slice(j+1).map(k=>[i,k]));
  let shortStructure=maxPairs.length>0&&maxPairs.every(([i,j])=>{
    const q=hull(V[i]|V[j]).p;
    return q!==null&&r.get(q)<=3;
  });
  if(shortStructure){
    assert(P.every(x=>r.get(x)<=2));results.maximalPairs+=maxPairs.length;
  }
  const L=Math.max(2,...S.filter(x=>r.get(x)===2).map(size));
  if(shortStructure){
    assert(P.every(x=>size(x)<=L));
    assert(d.filter(x=>x<=4*L).length>=3*n/4);
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const u=V[i]|V[j],neither=S.filter(x=>!(x&u)).length;
    const {p,g}=hull(u),fi=S.filter(x=>x&V[i]).length,fj=S.filter(x=>x&V[j]).length;
    const staircase=[0,...P].filter(x=>!(x&u));
    assert(new Set(staircase).size===staircase.length&&staircase.every(x=>s.has(x)));
    assert(neither>=staircase.length&&staircase.length>=n+1-d[i]-d[j]);
    assert.equal(g-neither,fi+fj-M);
    if(p!==null&&r.get(p)>=4){
      assert(g<=n-size(p)+1);
      if(g>=n+1-d[i]-d[j]){
        assert(size(p)<=d[i]+d[j]);results.rankFourCompression++;
      }
    }
    if(shortStructure&&d[i]<=4*L&&d[j]<=4*L)results.lightPairFloors++;
    results.pairs++;
  }
  results.missingCoatoms+=P.filter(x=>size(x)>1).length;
  results.families++;
}
let seed=0x2e7b8003;
const rnd=m=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%m;};
for(let z=0;z<640;z++){
  const n=8+rnd(5),v=Array.from({length:n},(_,i)=>1<<i),p=v.slice(),parents=1+rnd(3);
  const U=(1<<n)-1;
  for(let i=0;i<parents;i++)p[i]|=v[parents+rnd(n-parents)];
  const maximal=v.map((_,i)=>i).filter(i=>!p.some((q,j)=>j!==i&&incl(q,v[i])));
  const S=new Set([0,...p]);
  if(z%2===0){
    for(let j=0;j<maximal.length;j++)for(let k=j+1;k<maximal.length;k++)S.add(p[maximal[j]]|p[maximal[k]]);
  }else for(let j=0;j<24;j++){
    let x=0;
    for(let k=0;k<2+rnd(4);k++)x|=p[rnd(n)];
    if(x!==U)S.add(x);
  }
  for(const a of S)for(const b of S)S.add(a&b);
  audit(n,S);
}
// A rank-four pair fiber with a low enough dominance floor to exercise compression.
{
  const V=Array.from({length:12},(_,i)=>1<<i),g=new Set([0,...V.slice(0,4),5,13,15,31,47]);
  for(let i=4;i<12;i++)g.add(V[i]|(i<8?1:2));
  for(const a of g)for(const b of g)g.add(a&b);
  audit(12,g);
}
assert(results.rankFourCompression>0&&results.maximalPairs>1000&&results.lightPairFloors>1000&&results.missingCoatoms>0);
console.log(results);
