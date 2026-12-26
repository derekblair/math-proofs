import assert from 'node:assert/strict';
const mod=x=>((x%5)+5)%5;
const eq=x=>mod(x)===0;
const pm=(d,k)=>eq(d-k)||eq(d+k);
const V=Array.from({length:100},(_,i)=>[Math.floor(i/25),Math.floor(i/5)%5,i%5]);
// Hafner's Definition 2, expressed as modular predicates, not source code.
function adjacent(X,Y){
 const [i,x,y]=X,[j,u,v]=Y;
 if(i>j)return adjacent(Y,X);
 if(i===j)return x===u&&pm(y-v,1+(i&1));
 if(i===0&&j===1)return eq(y-u*x-v);
 if(i===1&&j===2)return eq(y-2*(x-u)**2-v);
 if(i===2&&j===3)return eq(y-(2*x*x+3*u*x-u*u+v));
 if(i===0&&j===3)return eq(y-(x-u)**2-v);
 if(i===0&&j===2)return pm(y-3*x*x-u*x-v,1);
 if(i===1&&j===3)return pm(y-x*x+u*x-v,2);
 throw Error("unreachable");
}
const A=V.map(x=>V.map(y=>+adjacent(x,y)));
const dot=(x,y)=>x.reduce((z,v,i)=>z+v*y[i],0);
for(let i=0;i<100;i++)for(let j=0;j<100;j++){
 assert.equal(A[i][j],A[j][i]);
 assert.equal(dot(A[i],A[j]),i===j?22:A[i][j]?0:6);
}
const C=Array.from({length:50},(_,i)=>i);
for(const i of C)assert.equal(C.reduce((a,j)=>a+A[i][j],0),7);
const ed=(I,W)=>I.reduce((s,i,k)=>s+I.slice(k+1).reduce((r,j)=>r+A[i][j]*W[i]*W[j],0),0);
assert.equal(ed(C,Array(100).fill(1)),175);
let weights=0;
for(let n=100;n<=1500;n++){
 const W=Array.from({length:100},(_,i)=>Math.floor(n/100)+(i<(n%100)?1:0));
 const size=C.reduce((s,i)=>s+W[i],0), imbalance=Math.abs(size-Math.floor(n/2));
 assert(imbalance<=100);
 const e=ed(C,W);
 assert(10000*e<=175*(n+100)**2);
 if(n%100===0) assert.equal(e,175*(n/100)**2);
 weights++;
}
console.log(JSON.stringify({orderedCodegrees:10000,halfEdges:175,weightFixtures:weights}));
