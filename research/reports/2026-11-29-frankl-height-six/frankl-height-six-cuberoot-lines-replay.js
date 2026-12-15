"use strict";
const assert=require("node:assert/strict");
function size(x){let k=0;for(;x;x&=x-1)k++;return k;}
const C=(n,k)=>{let r=1;if(n<k)return 0;for(let i=1;i<=k;i++)r=r*(n+1-i)/i;return r;};
const sub=(x,y)=>(x&y)===x;
const stats={families:0,activeFiveSets:0,inactiveFiveSets:0,activeTriples:0,planeCharges:0,highRankFibers:0};
function replay(n,g){
  const S=[...g].sort((a,b)=>a-b),U=(1<<n)-1;assert(S[0]===0&&!g.has(U));
  const rk=new Map();
  for(const x of S){let d=0;for(const y of S){if(y>=x)break;if(sub(y,x))d=Math.max(d,1+rk.get(y));}assert(d<=5);rk.set(x,d);}
  const lines=S.filter(x=>rk.get(x)===2),planes=S.filter(x=>rk.get(x)===3),trips=[],K=Math.max(2,...lines.map(size));
  for(const L of lines)for(const R of lines)if(L!==R)assert(size(L&R)<=1);
  const T=1+Math.max(3,...planes.map(size)), tCharge=new Map(),pCharge=new Map();
  let inactive=0,activeMass=0,rankThreeMass=0,highRankMass=0;
  for(let x=0;x<=U;x++)if(size(x)===3&&!lines.some(L=>sub(x,L)))trips.push(x);
  for(const a of trips){
    const p=planes.filter(H=>sub(a,H));assert(p.length<=1);
    if(p.length)tCharge.set(p[0],(tCharge.get(p[0])||0)+1);
  }
  for(let x=0;x<=U;x++)if(size(x)===5){
    const active=trips.some(y=>sub(y,x)),above=S.filter(y=>sub(x,y));
    assert.equal(!active,lines.some(L=>sub(x,L)));
    if(!active){inactive++;continue;}
    stats.activeFiveSets++;activeMass+=above.length;
    if(!above.length)continue;
    const H=above.reduce((a,b)=>a&b),r=rk.get(H);
    assert(r>=3);
    if(r===3){
      assert(above.length<=1+(n-size(H))+C(n-size(H),2));
      pCharge.set(H,(pCharge.get(H)||0)+1);rankThreeMass+=above.length;stats.planeCharges++;
    }else{
      assert(above.length<=n);highRankMass+=above.length;stats.highRankFibers++;
    }
  }
  assert.equal(inactive,lines.reduce((s,x)=>s+C(size(x),5),0));
  assert(10*inactive<=C(n,2)*C(K-2,3));
  for(const [H,N] of pCharge)assert(N<=(tCharge.get(H)||0)*C(size(H)-3,2));
  assert(rankThreeMass<=n*n*C(n,3)*C(T-3,2));
  assert(highRankMass<=n*C(n,5));
  assert.equal(activeMass,rankThreeMass+highRankMass);
  stats.families++;stats.inactiveFiveSets+=inactive;stats.activeTriples+=trips.length;
}
let seed=0x13e391ab;
const rnd=m=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%m;};
for(let z=0;z<500;z++){
  const n=8+rnd(5),v=Array.from({length:n},(_,i)=>1<<i),g=new Set([0,...v]);
  if(z%5===0){
    g.add(63);for(let i=6;i<n;i++)g.add(63|v[i]);
  }else if(z%5===1){
    for(const x of [127,7,25,97,42,82,76,52])g.add(x);
    for(let i=7;i<n;i++)if((127|v[i])!==(1<<n)-1)g.add(127|v[i]);
  }else for(let j=0;j<32;j++){
    const k=2+rnd(4);let x=0;
    while(size(x)<k)x|=v[rnd(n)];
    g.add(x);
  }
  for(const x of g)for(const y of g)g.add(x&y);
  replay(n,g);
}
assert(stats.planeCharges>0&&stats.inactiveFiveSets>0&&stats.highRankFibers>0);
console.log(stats);
