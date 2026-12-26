"use strict";
const assert=require("node:assert/strict");
const rng=(()=>{let s=1337;return n=>((s=(Math.imul(s,1664525)+1013904223)>>>0)>>>12)%n;})();
const range=n=>Array.from({length:n},(_,i)=>i);
let runs=0,light=0,heavy=0,empty=0,zeros=0,members=0;
for(let seed=0;seed<180;seed++){
 const [na,nb,nc,nd,ne]=range(5).map(()=>2+rng(6));const N=[na,nb,nc,nd,ne];
 const v=N.map(range),U=N.map(n=>range(n).map(()=>BigInt(rng(9)-4)));
 const S={},F={};
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
  S[10*i+j]=v[i].map(()=>v[j].map(()=>rng(4)!==0));
  F[10*i+j]=v[i].map(x=>v[j].map(y=>S[10*i+j][x][y]?BigInt(rng(9)-4):0n));
 }
 const groupA=v[0].map(()=>rng(3));const boxes=[],AB=v[0].map(()=>v[1].map(()=>0n));
 for(let g=0;g<3;g++){
  const h=v[1].map(()=>rng(3));
  const A=v[0].filter(x=>groupA[x]===g);
  for(let t=0;t<2;t++){
   const B=v[1].filter(y=>h[y]===t);
   if(A.length&&B.length){boxes.push([A,B]);for(const a of A)for(const b of B){assert.equal(AB[a][b],0n);AB[a][b]=1n;}}
  }
 }
 F[1]=AB;const f=(i,j,x,y)=>F[10*i+j][x][y];
 let direct=0n;
 for(const a of v[0])for(const b of v[1])for(const c of v[2])for(const d of v[3])for(const e of v[4]){
  let w=[a,b,c,d,e].reduce((w,x,i)=>w*U[i][x],1n),X=[a,b,c,d,e];
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)w*=f(i,j,X[i],X[j]);
  direct+=w;
 }
 const occ=(s,x)=>boxes.reduce((n,R)=>n+ +R[s].includes(x),0);
 for(const z of [0,1,4,11,100]){
  let actual=0n,M=0;
  for(const [A,B] of boxes){
   const X=A.flatMap(a=>v[2].filter(c=>S[2][a][c]).map(c=>[a,c]));
   const Y=B.flatMap(b=>v[3].filter(d=>S[13][b][d]).map(d=>[b,d]));
   M+=X.length+Y.length;
   zeros+=X.filter(([a,c])=>f(0,2,a,c)===0n).length+Y.filter(([b,d])=>f(1,3,b,d)===0n).length;
   if(!X.length||!Y.length){empty++;continue;}
   if(Math.max(X.length,Y.length)<=z){
    light++;
    for(const [a,c] of X)for(const [b,d] of Y)for(const e of v[4])
     actual+=U[0][a]*U[1][b]*U[2][c]*U[3][d]*U[4][e]*f(0,2,a,c)*f(1,3,b,d)*f(0,3,a,d)*f(1,2,b,c)*f(2,3,c,d)*f(0,4,a,e)*f(2,4,c,e)*f(1,4,b,e)*f(3,4,d,e);
   }else{
    heavy++;
    for(const c of v[2])for(const d of v[3])for(const e of v[4]){
     const p=A.reduce((w,a)=>w+U[0][a]*f(0,2,a,c)*f(0,3,a,d)*f(0,4,a,e),0n);
     const q=B.reduce((w,b)=>w+U[1][b]*f(1,2,b,c)*f(1,3,b,d)*f(1,4,b,e),0n);
     actual+=p*q*U[2][c]*U[3][d]*U[4][e]*f(2,3,c,d)*f(2,4,c,e)*f(3,4,d,e);
    }
   }
  }
  const W=S[2].reduce((s,R,a)=>s+occ(0,a)*R.filter(Boolean).length,0)+S[13].reduce((s,R,b)=>s+occ(1,b)*R.filter(Boolean).length,0);
  assert.equal(actual,direct);assert.equal(M,W);members+=M;runs++;
 }
}
assert(light&&heavy&&empty&&zeros);
const L=10000n,A=6320n,B=5078n,Z=7460n,E=17822n,T=A+Z-L;
assert(2n*B<=3n*T&&T<=A&&A<=2n*B&&Z<=2n*B);
assert(8n*L+17n*(L-A)<8n*E);
assert(L*L+15890n*(L-B)<L*E);
assert(Z*Z<4n*B*(E-L-B));
assert((3n*T+2n*B)**2n<8n*T*(E-L+Z));
console.log(JSON.stringify({runs,light,heavy,empty,zeros,members,rational:"PASS",signed:"PASS"}));
