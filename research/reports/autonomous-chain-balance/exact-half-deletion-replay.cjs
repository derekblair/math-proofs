'use strict';
const assert=require('node:assert/strict');
function bin(n,k){if(k<0||k>n)return 0n;let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;}
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function frac(a,b){const g=gcd(a,b);return String(a/g)+'/'+String(b/g);}
function fixture(a,r){
 const n=2*a+1,den=bin(n,a+1);
 function before(i,j){let z=0n;for(let h=i;h<=i+j-1;h++)z+=bin(i+j-1,h)*bin(n-i-j+1,a+1-h);return z;}
 let risk=0n,cmp=0n;for(let j=1;j<=r;j++){risk+=den-before(1,j);for(let i=1;i<=r;i++)cmp+=before(i+1,j);}
 return {a,r,den,risk,cmp,riskDen:den*BigInt(r),cmpDen:den*BigInt(r*r)};
}
let results=[];for(const [a,r] of [[5,2],[6,2],[100,3],[1000,3]]){const f=fixture(a,r);assert(3n*f.risk<f.riskDen);assert(3n*f.cmp<f.cmpDen);results.push({a,r,risk:frac(f.risk,f.riskDen),comparison:frac(f.cmp,f.cmpDen)});}
// Independent exact literal DP on the smallest fixture.
const P=[0,1,1,7,15,31,0,0,192,448,960],M=(1<<11)-1; // 0<1,2<3<4<5, and 6,7<8<9<10
function count(pre,S){const e=new Array(M+1).fill(0n);e[0]=1n;for(let m=1;m<=M;m++)if((m&S)===m)for(let i=0;i<11;i++)if((m>>i&1)&&!(pre[i]&m))e[m]+=e[m^(1<<i)];return e[S];}
const Q=M^1;function before(pre,S,i,j){const r=pre.slice();r[j]|=1<<i;return count(r,S);}
assert.equal(count(P,M),1848n);assert.equal(count(P,Q),1008n);
assert.equal(count(P,M^(1<<6)),420n);assert.equal(count(P,M^(1<<7)),420n);
assert.equal(before(P,M,6,0),588n);assert.equal(before(P,M,7,0),588n);
assert.equal(before(P,Q,1,6),504n);assert.equal(before(P,M,1,6),609n);
console.log(JSON.stringify(results,null,2));