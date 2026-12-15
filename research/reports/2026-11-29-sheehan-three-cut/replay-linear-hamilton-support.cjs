'use strict';
const assert=require('node:assert/strict');
const mod=(x,m)=>(x%m+m)%m;
const seq=m=>Array.from({length:m},(_,i)=>i);
function setup(m){
  const H=seq(m).flatMap(i=>[[i,m+i],[i,m+mod(i+1,m)]]);
  const F=seq(m).flatMap(i=>[1+(i&1),2+(i&1)].map(d=>[i,m+mod(i-d,m)]));
  const K=new Set(H.concat(F).map(e=>e.join(',')));
  assert.equal(K.size,4*m);
  return [H,F];
}
function adj(n,edges){
  const a=seq(n).map(()=>[]);
  for(const [u,v] of edges){a[u].push(v);a[v].push(u)}
  return a;
}
function hamilton(n,E){
  const a=adj(n,E);if(a.some(l=>l.length!==2))return false;
  let u=0,seen=new Set([u]);for(let v=a[0][0];v!==0;){
    if(seen.has(v))return false;seen.add(v);
    const w=a[v].find(x=>x!==u);u=v;v=w;
  }return seen.size===n;
}
function construct(m,H,F){
  // Odd cuts, omit 3, use forward phase at 1, gap 4 from 1 to 5.
  const cut=seq(m).filter(i=>(i&1)&&i!==3), flags=cut.map(i=>+(i===1));
  const R=cut.map((i,k)=>[i,m+mod(i+flags[k],m)]);
  const B=cut.map((i,k)=>[i,R[mod(k-1,cut.length)][1]]);
  const f=new Set(F.map(e=>e.join(','))),r=new Set(R.map(e=>e.join(',')));
  assert(B.every(e=>f.has(e.join(','))));
  const J=H.filter(e=>!r.has(e.join(','))).concat(B);
  assert.equal(B.length,m/2-1);assert(hamilton(2*m,J));
}
let minimumSwitches=0;
for(let m=8;m<=600;m+=4){
  const [H,F]=setup(m), ix=seq(m).filter(i=>i%4===1);
  const R=new Set(ix.map(i=>[i,m+mod(i+1,m)].join(',')));
  const B=ix.map(i=>[i,m+mod(i-3,m)]);
  const blue=new Set(F.map(e=>e.join(',')));
  assert(B.every(e=>blue.has(e.join(','))));
  const J=H.filter(e=>!R.has(e.join(','))).concat(B), A=adj(2*m,J);
  const seen=new Set;
  for(let v=0;v<2*m;v++)if(!seen.has(v)){
    const queue=[v];seen.add(v);
    for(const u of queue){assert.equal(A[u].length,2);for(const w of A[u])if(!seen.has(w)){seen.add(w);queue.push(w)}}
    assert.equal(queue.length,8);
  }
  assert(!hamilton(2*m,J));minimumSwitches++;
}
let witnesses=0,literalCycles=0,walkNodes=0, windingOneSwitches=0, quotientChecks=0;
for(let m=6;m<=600;m+=2){
  const [H,F]=setup(m);
  assert(hamilton(2*m,H));construct(m,H,F);witnesses++;
}
for(let m=6;m<=12;m+=2){
  const [H,F]=setup(m),a=adj(2*m,H.concat(F)), red=new Set(H.map(e=>e.join(',')));
  const isB=(x,y)=>+!red.has([Math.min(x,y),Math.max(x,y)].join(','));
  let best=Infinity;
  function walk(v,seen,used){
    walkNodes++;if(seen===(1<<(2*m))-1){
      if(!a[v].includes(0))return;
      const k=used+isB(v,0);literalCycles++;if(k>0)best=Math.min(best,k);return;
    }
    for(const y of a[v])if(!(seen&(1<<y)))walk(y,seen|(1<<y),used+isB(v,y))
  }
  walk(0,1,0);assert.equal(best,m/2-1);
}
for(let m=6;m<=18;m+=2){
 const [H,F]=setup(m), seen=new Set;
 for(let start=0;start<m;start++){
  function walk(i,end,steps){
   if(i===end){
    const byLeft=steps.map(([a,b,f])=>[a,b,f]).sort((a,b)=>a[0]-b[0]);
    const id=JSON.stringify(byLeft);if(seen.has(id))return;seen.add(id);windingOneSwitches++;
    // f in step from L_a to R_b, then to L_(b−f). Shift f to trailing vertex.
    const flags=byLeft.map(([a])=>byLeft.find(([u,b,f])=>mod(b-f,m)===a)[2]);
    const R=new Set(byLeft.map(([u,b,f])=>[mod(b-f,m),m+b].join(',')));
    const B=byLeft.map(([a,b])=>[a,m+b]);
    const J=H.filter(e=>!R.has(e.join(','))).concat(B), k=flags.length;
    const connected=hamilton(2*m,J);
    if(flags.reduce((a,b)=>a+b,0)>=2)assert(!connected);
    if(flags.reduce((a,b)=>a+b,0)===1)assert(connected);
    if(connected)assert(k>=m/2-1);
    const Q=flags.map((c,i)=>{
      const j=mod(i-1,k), d=flags[j];return [d?i:j,c?i:mod(i+1,k)];
    });
    const adjQ=adj(k,Q), reached=new Set([0]), queue=[0];
    for(const v of queue)for(const w of adjQ[v])if(!reached.has(w)){reached.add(w);queue.push(w)}
    assert.equal(reached.size===k,connected);quotientChecks++;
    return;
   }
   for(const d of [1+(i&1),2+(i&1)])for(const f of [0,1]){
     const j=i-d-f;if(j>=end)walk(j,end,[...steps,[mod(i,m),mod(i-d,m),f]])
   }
  }
  walk(start,start-m,[]);
 }
}
console.log({minimumSwitches,witnesses,literalCycles,walkNodes,windingOneSwitches,quotientChecks});
