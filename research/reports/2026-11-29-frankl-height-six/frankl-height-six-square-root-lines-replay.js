"use strict";
const assert=require("node:assert/strict"), sub=(x,y)=>(x&y)===x;
const stats={families:0,covers:0,productIntersections:0,properTraceInjections:0,properTraceMembers:0};
function check(n,G){
  const U=(1<<n)-1,S=[...G];
  for(const a of S)for(const b of S)if(!G.has(a&b))return;
  stats.families++;
  for(const P of S)for(const Q of S){
    if((P|Q)!==U)continue;
    const A=S.filter(X=>sub(P,X)),B=S.filter(Y=>sub(Q,Y)),seen=new Set();
    for(const X of A)for(const Y of B){
      const Z=X&Y;
      assert(G.has(Z));assert(!seen.has(Z));
      assert((P|(Z&Q))===X);assert((Q|(Z&P))===Y);
      seen.add(Z);stats.productIntersections++;
    }
    assert(A.length*B.length<=S.length);stats.covers++;
    if(!G.has(U)&&!sub(P,Q)){
      const N=new Set();
      for(const X of A){
        const H=X&Q;
        assert(G.has(H)&&!sub(P,H)&&!sub(Q,H)&&!N.has(H));
        assert((P|H)===X);
        N.add(H);stats.properTraceMembers++;
      }
      assert(A.length<=S.filter(X=>!sub(P,X)&&!sub(Q,X)).length);
      stats.properTraceInjections++;
    }
  }
}
for(let n=1;n<=4;n++){
  const m=1<<n;
  for(let z=1;z<1<<m;z++){
    const G=new Set();for(let x=0;x<m;x++)if((z>>x)&1)G.add(x);
    check(n,G);
  }
}
let seed=0x593c7b51;
const rnd=m=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%m;};
for(let j=0;j<800;j++){
  const n=5+rnd(3),m=1<<n,U=m-1,G=new Set([0]);
  const P=1+rnd(m-2),Q=(U^P)|(rnd(m)&P);G.add(P);if(Q!==U)G.add(Q);
  for(let i=0;i<20;i++){
    const x=rnd(m);
    if(x!==U||j%3===0)G.add(x);
  }
  for(const a of G)for(const b of G)G.add(a&b);
  check(n,G);
}
assert(stats.properTraceInjections>0&&stats.productIntersections>0);
console.log(stats);
