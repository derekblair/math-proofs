"use strict";
const assert = require("node:assert/strict");
const L=5,all=(1<<L)-1;
const pair=[];
for(let x=0;x<L;x++)for(let y=x+1;y<L;y++)pair.push((1<<x)|(1<<y));
function graph(m){
  const n=L+m.length,F=(1<<n)-1,C=F^all,out=[];
  for(let i=0;i<L;i++){
    let w=1<<i;
    for(let j=0;j<m.length;j++)if(m[j]&(1<<i)) w|=1<<(L+j);
    out.push(w);
  }
  for(const s of m)out.push(C|s);
  return out;
}
function gammaAtMost(A,k) {
  const n=A.length,F=(1<<n)-1;
  function go(i,d,w){
    if(w===F)return true;
    if(!d)return false;
    for(let j=i;j<n;j++)if(go(j+1,d-1,w|A[j]))return true;
    return false;
  }
  return go(0,k,0);
}
function partitionCompletion(A,m,u,v){
  const bit=(1<<u)|(1<<v);
  assert(m.every(s=>(s&bit)!==bit));
  const part=Array.from({length:L},(_,i)=>i===u?0:i===v?1:2);
  for(const s of m)part.push(s&(1<<u)?0:s&(1<<v)?1:2);
  const masks=[0,0,0];part.forEach((c,i)=>masks[c]|=1<<i);
  return A.map((w,i)=>w|masks[part[i]]);
}
let relevant=0,construct=0,other=0;
for(let s=0;s<(1<<pair.length);s++){
  const m=pair.filter((_,j)=>s&(1<<j)),A=graph(m);
  if(gammaAtMost(A,2)||!gammaAtMost(A,3)){other++;continue;}
  relevant++;
  if(m.length===10)continue;
  const miss=pair.find(q=>!m.includes(q));
  const uv=Array.from({length:L},(_,i)=>i).filter(i=>miss&(1<<i));
  assert.equal(uv.length,2);
  const H=partitionCompletion(A,m,...uv);
  assert(gammaAtMost(H,3)&&!gammaAtMost(H,2));construct++;
}
let seed=23127,withTriple=0;
for(let t=0;t<16000;t++){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  const a=[];
  for(let j=0;j<8;j++){
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    const b=(seed>>>10)&31;
    if(b.toString(2).replace(/0/g,"").length<=3)a.push(b);
  }
  const G=graph(a);
  if(!a.some(x=>x.toString(2).replace(/0/g,"").length===3)||gammaAtMost(G,2)||!gammaAtMost(G,3))continue;
  const q=pair.find(k=>a.every(x=>(x&k)!==k));
  assert(q!==undefined);
  const uv=Array.from({length:L},(_,i)=>i).filter(i=>q&(1<<i));
  const H=partitionCompletion(G,a,...uv);
  assert(gammaAtMost(H,3)&&!gammaAtMost(H,2));withTriple++;
}
console.log(JSON.stringify({pairSupports:1024,gamma3:relevant,sparseGamma3PreservingCompletions:construct,nonGamma3:other,denseScopeWitness:1,tripleControls:withTriple}));
