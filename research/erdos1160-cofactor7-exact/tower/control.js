"use strict";
const assert=require("node:assert/strict");
const W=[1,2,4],U=[3,5,6],T=[0],mods=[T,W,U];
function sums(A,B,sym=false){let C=Array(7).fill(0);for(let i=0;i<A.length;i++)for(let j=sym?i:0;j<B.length;j++)C[(A[i]+B[j])%7]++;return unpack(C)}
function unpack(C){for(const A of mods)for(const i of A)assert(C[i]===C[A[0]]);return [C[0],C[1],C[3]]}
assert.deepEqual(sums(W,W),[0,1,2]);assert.deepEqual(sums(U,U),[0,2,1]);
assert.deepEqual(sums(W,U),[3,1,1]);assert.deepEqual(sums(W,W,true),[0,1,1]);assert.deepEqual(sums(U,U,true),[0,1,1]);
let count=0;
for(let s=0;s<=8;s++)for(let t=0;t<=8;t++)for(let u=0;u<=8;u++){
 let vals=Array(s).fill(0);
 for(let i=0;i<t;i++)vals.push(...W);for(let i=0;i<u;i++)vals.push(...U);
 const C=sums(vals,vals,true), B=q=>q*(q-1)/2;
 assert.deepEqual(C,[s*(s+1)/2+3*t*u,s*t+t+u+B(t)+2*B(u)+t*u,s*u+t+u+2*B(t)+B(u)+t*u]);
 const I=sums(vals,W),J=sums(vals,U),K=sums(vals,T);
 assert.deepEqual([I[0],I[1],I[2]+1],[3*u,s+t+u,2*t+u+1]);
 assert.deepEqual([J[0],J[1]+1,J[2]],[3*t,t+2*u+1,s+t+u]);
 assert.deepEqual(K,[s,t,u]);count++;
}
for(let a=128;a<=2048;a++){
 const m=a+3,z=[-3,-2,-1][m%3],l=(m-z)/3,k=m-l,n=k*(k+1)/2;
 assert(2*m-1-k*l<=-2 && l-n<=-2);
 const E=l*n-k*k-l*l-1;
 assert(27*(E+a+3)>=2*a**3);
 assert(750000n*(BigInt(E)-BigInt(10*a+8))>46914n*BigInt(a)**3n+625000n*BigInt(a)**2n);
}
console.log("all C7 tensor symmetrization and",count,"head profiles PASS");
console.log("clean scalar high diagnostics 128..2048 PASS");