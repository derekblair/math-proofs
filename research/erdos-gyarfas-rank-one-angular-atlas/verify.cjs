'use strict';
const assert=require('node:assert/strict');
const {G,bit,quotient,adjacency,enumSubgroups}=require('./groups.cjs');
const {net,rank}=require('./winding.cjs');
const charts=require('./charts.json');
const E=[[0,1,0],[0,2,0],[0,3,0],[1,2,1],[1,3,8],[2,3,64]];
const neg=x=>G[x].indexOf(0), edge=(a,b)=>a===b?0:a>b?neg(edge(b,a)):E.find(e=>e[0]===a&&e[1]===b)[2];
const perms=a=>a.length?a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(b=>[v,...b])):[[]];
const ids=Array.from({length:512},(_,j)=>j);
const maps=perms([0,1,2,3]).map(p=>{
 const tree=p.map(v=>edge(p[0],v));
 const chords=E.slice(3).map(([a,b])=>G[G[tree[a]][edge(p[a],p[b])]][neg(tree[b])]);
 const M=ids.map(x=>{
  let z=0;for(let k=0;k<3;k++)for(let i=0;i<(x>>(3*k)&7);i++)z=G[z][chords[k]];return z;
 });
 assert.equal(new Set(M).size,512);
 for(const [a,b,k] of E)assert.equal(G[M[k]][tree[b]],G[tree[a]][edge(p[a],p[b])]);
 return {p,tree,M};
});
function image(H,M){let K=0n;for(const i of ids)if(H&bit[i])K|=bit[M[i]];return K;}
function verifyChart(J,w){
 const A=adjacency(quotient(J,true));
 assert.equal(w.ell,8);assert.equal(w.branch.length,4);assert.equal(w.interior.length,6);
 for(const q of w.interior)assert.equal(q.length,7);
 const vertices=[...w.branch,...w.interior.flat()];
 assert.equal(new Set(vertices).size,46);
 assert(vertices.every(i=>Number.isSafeInteger(i)&&i>=0&&i<A.length));
 for(let i=0;i<6;i++){
  const [a,b]=E[i],P=[w.branch[a],...w.interior[i],w.branch[b]];
  for(let j=1;j<P.length;j++)assert(A[P[j-1]].includes(P[j]));
 }
 const r=rank(net(w));assert(r<=1);return r;
}
const groups=enumSubgroups();
assert.equal(groups.length,802);
const good=new Map(), kinds=[0,0];
for(const {H:h,J:j,w} of charts){
 const H=BigInt(h),J=BigInt(j);
 assert(groups.includes(H)&&groups.includes(J)&&(H&J)===H);
 assert(!good.has(H));assert(maps.every(({M})=>image(H,M)>=H));
 const r=verifyChart(J,w);kinds[r]++;good.set(H,{J,r});
}
const misses=new Map(),profile={};let covered=0,orb=0;
for(const H of groups){
 const s=quotient(H);if(!s)continue;
 const O=maps.map(({M})=>image(H,M)),K=O.reduce((x,y)=>x<y?x:y);
 if(K===H)orb++;
 const n=s.R.length; profile[n]=(profile[n]??0)+1;
 if(!good.has(K)){misses.set(K,(misses.get(K)??0)+1);continue;}
 const {J}=good.get(K), idx=O.indexOf(K), {M,p,tree}=maps[idx];
 // J lives in the target (original) coordinates; use its inverse image for
 // the relabeled quotient. Build and check the explicit covering isomorphism.
 let L=0n;for(const x of ids)if(J&bit[M[x]])L|=bit[x];
 assert(groups.includes(L)&&(H&L)===H);
 const X=quotient(L,true),Y=quotient(J,true), A=adjacency(X),B=adjacency(Y);
 const f=A.map((_,i)=>4*Y.s[G[M[X.R[i>>2]]][tree[i&3]]]+p[i&3]);
 assert.equal(new Set(f).size,B.length);
 for(let i=0;i<A.length;i++)for(const y of A[i])assert(B[f[i]].includes(f[y]));
 covered++;
}
assert.equal(orb,70);assert.equal(covered,543);
assert.deepEqual([...misses].map(([h,k])=>[String(h),k]).sort(),[['12273903644374837845',6],['71777214294589695',12]]);
assert.deepEqual(kinds,[16,52]);
console.log(JSON.stringify({subgroups:802,exponentEightNoncyclic:561,orbitRepresentatives:orb,covered,atlas:charts.length,rankZero:kinds[0],rankOne:kinds[1],uncovered:[...misses].map(([h,k])=>[String(h),k]),profile}));
