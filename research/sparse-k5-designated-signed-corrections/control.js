"use strict";
const assert=require("node:assert/strict");
const V=n=>Array.from({length:n},(_,i)=>i);
let S0=574132;function R(n){S0=(Math.imul(S0,1664525)+1013904223)>>>0;return (S0>>>10)%n;}
let count={fixtures:0,liveCancellations:0,negativeCorrections:0,overlaps:0,highResidualTerms:0,lowResidualTerms:0,strictLineWitnesses:0,nonzero:0};
for(const n of [3,4,5])for(let seed=0;seed<56;seed++){
 const Vn=V(n),role=V(5),N=n*5;
 const edges=role.flatMap(i=>role.filter(j=>j>i).map(j=>[i,j]));
 const U=role.map(()=>Vn.map(()=>R(5)-2));
 const w=edges.map(()=>Vn.map(()=>Vn.map(()=>R(5)-2)));
 const F=Array.from({length:N},()=>Array(N).fill(false));
 const box=[];
 for(let k=0;k<6;k++){
  const a=Vn.filter(x=>k<2?x<2:R(3)>0),b=Vn.filter(x=>k<2?x<2:R(3)>0);
  const left=Vn.map(()=>k<2?(k===0?1:-1):R(5)-2), right=Vn.map(()=>k<2?1:R(5)-2);
  box.push([a,b,left,right]);
  for(const x of a)for(const y of b)F[x][n+y]=F[n+y][x]=true;
 }
 let res=Vn.map(a=>Vn.map(b=>a===0&&b===0?0:R(4)?0:R(5)-2));
 for(const a of Vn)for(const b of Vn)if(res[a][b]){F[a][n+b]=F[n+b][a]=true;if(res[a][b]<0)count.negativeCorrections++;}
 let declared=box.reduce((sum,[A,B])=>sum+A.length*B.length,0),seen=0;
 for(const a of Vn)for(const b of Vn)if(F[a][n+b])seen+=box.filter(([A,B])=>A.includes(a)&&B.includes(b)).length;
 assert.equal(declared,seen);
 for(let r=1;r<edges.length;r++){const [i,j]=edges[r];for(const a of Vn)for(const b of Vn)if(seed%5===0||R(4)>0)F[i*n+a][j*n+b]=F[j*n+b][i*n+a]=true;}
 const value=(i,j,a,b)=>w[edges.findIndex(([r,s])=>r===i&&s===j)][a][b];
 const deg=Array.from({length:N},(_,i)=>F[i].filter(Boolean).length),threshold=2*n+seed%(2*n),high=(j,a)=>deg[j*n+a]>threshold;
 const rank=Vn.map(a=>Vn.map(b=>{
   const qq=box.filter(([A,B])=>A.includes(a)&&B.includes(b));
   if(qq.length>1)count.overlaps++;
   let v=qq.reduce((s,[A,B,l,r])=>s+l[a]*r[b],0);
   if(a===0&&b===0&&v===0&&qq.length>1)count.liveCancellations++;
   return v;
 }));
 let total=0, core=0,low=0, boxes=0;
 for(const c of Vn)for(const d of Vn)for(const e of Vn){
  const base=U[2][c]*U[3][d]*U[4][e];
  const other=[c,d,e];
  let t=base;
  for(const [i,j] of edges)if(i>=2)t*=F[i*n+other[i-2]][j*n+other[j-2]]?value(i,j,other[i-2],other[j-2]):0;
  const twin=(i,x)=>U[i][x]*other.reduce((s,z,k)=>s*(F[i*n+x][(k+2)*n+z]?value(i,k+2,x,z):0),1);
  for(const [A,B,l,r] of box)boxes+=t*A.reduce((s,a)=>s+twin(0,a)*l[a],0)*B.reduce((s,b)=>s+twin(1,b)*r[b],0);
  for(const a of Vn)for(const b of Vn){
   let z=t*twin(0,a)*twin(1,b);total+=z*(rank[a][b]+res[a][b]);
   if(res[a][b]&&z){
    if([a,b,c,d,e].every((x,i)=>high(i,x)))count.highResidualTerms++;else count.lowResidualTerms++;
   }
  }
 }
 const P=Vn.flatMap(a=>Vn.filter(b=>res[a][b]!==0).map(b=>[a,b]));
 const Q=Vn.flatMap(c=>Vn.filter(d=>F[2*n+c][3*n+d]).map(d=>[c,d]));
 // Actual AB and CD axes, singleton E; test exact three-array factorization.
 for(const [a,b] of P)for(const [c,d] of Q)for(const e of Vn){
  if(![a,b,c,d,e].every((x,i)=>high(i,x)))continue;
  const X=[a,b,c,d,e];let s=U[0][a]*U[1][b]*res[a][b]*U[2][c]*U[3][d]*value(2,3,c,d)*U[4][e];
  const group=[0,0,1,1,2];
  const G=[1,1,1];
  for(const [i,j] of edges)if(group[i]!==group[j])G[group[i]+group[j]-1]*=F[i*n+X[i]][j*n+X[j]]?value(i,j,X[i],X[j]):0;
  core+=s*G[0]*G[1]*G[2];
 }
 // First-low pin branch in literal form, retaining disjoint ordering.
 for(let p=0;p<5;p++)for(const v of Vn)if(!high(p,v))for(const [a,b] of P)for(const [c,d] of Q)for(const e of Vn){
  const X=[a,b,c,d,e];if(X[p]!==v||X.slice(0,p).some((x,i)=>!high(i,x)))continue;
  let z=res[a][b]*X.reduce((s,x,i)=>s*U[i][x],1);
  for(let k=1;k<edges.length;k++){
   const[i,j]=edges[k];z*=F[i*n+X[i]][j*n+X[j]]?w[k][X[i]][X[j]]:0;
  }
  low+=z;
 }
 assert.equal(total+0,boxes+low+core+0);if(total)count.nonzero++;count.fixtures++;
}
for(let k=2;k<=14;k++){
 const L=V(k).flatMap(a=>V(k*k).map(b=>[a+1,b+1])), P=V(k).flatMap(x=>V(2*k*k).map(y=>[x+1,y+1]));
 assert.equal(L.length,k**3);assert.equal(P.length,2*k**3);
 assert.equal(L.reduce((s,[a,b])=>s+V(k).filter(x=>a*(x+1)+b<=2*k*k).length,0),k**4);
 count.strictLineWitnesses++;
}
assert(Object.values(count).every(x=>x>0));console.log(JSON.stringify(count));
const scale=10000n;
function cert(u,L,F){
 const h=scale-L,p=scale*u,q=h*(scale+u);
 assert(scale+scale*L>=0n&&8n*scale+17n*L<=8n*F);
 assert(p>=q?scale+u<=F:(p+q)**2n<=4n*p*h*F);
}
cert(7460n,3800n,18076n);
cert(9000n,4300n,19164n);
cert(9500n,4500n,19572n);
cert(9900n,4660n,19925n);
cert(9980n,4705n,19999n);
console.log("exact designated-correction arithmetic budgets PASS");
