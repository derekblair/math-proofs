"use strict";
const assert=require('node:assert/strict');
const P=101, f=x=>(x%P+P)%P;
const pairs=n=>Array.from({length:n},(_,a)=>Array.from({length:n-a-1},(_,b)=>[a,a+b+1])).flat();
const G=pairs(5);let r=7;const rand=n=>(r=(Math.imul(r,1664525)+1013904223)>>>0)%n;
const inv=n=>{for(let i=1;i<P;i++)if(f(i*n)===1)return i;throw Error("zero");};
function brute(n,G,E,W){
 let ans=0; function rec(a,A,z){if(a===n.length){ans=f(ans+z);return;}for(let j=0;j<n[a];j++){let t=f(z*W[a][j]);for(let k=0;k<G.length;k++)if(G[k][1]===a)t=f(t*E[k][A[G[k][0]]][j]);if(t)rec(a+1,[...A,j],t);}}
 rec(0,[],1);return ans;
}
function comp(n,E,W){
 const idx=(i,j)=>G.findIndex(([a,b])=>i===a&&j===b);
 const T=new Map();let live=0,dropped=0;
 for(let a=0;a<n[0];a++)for(let b=0;b<n[1];b++){
  let z=f(E[0][a][b]*W[0][a]*W[1][b]);if(!z)continue;
  let C=[];
  for(let j=2;j<5;j++){const v=E[idx(0,j)][a].map((x,k)=>f(x*E[idx(1,j)][b][k]));
    const p=v.find(Boolean);if(p===undefined)break;z=f(z*p);C.push(v.map(x=>f(inv(p)*x)));}
  if(C.length!==3)continue;live++;
  const key=JSON.stringify(C);if(!T.has(key))T.set(key,{C,z:0});
  T.get(key).z=f(T.get(key).z+z);
 }
 const B=[];for(const row of T.values())if(row.z)B.push(row);else dropped++;
 const density=B.reduce((c,{C})=>c+C.flat().filter(Boolean).length,0)+[idx(2,3),idx(2,4),idx(3,4)].map(i=>E[i].flat().filter(Boolean).length).reduce((a,b)=>a+b,0);
 const e=[...Array.from({length:3},(_,j)=>B.map(row=>row.C[j])),E[idx(2,3)],E[idx(2,4)],E[idx(3,4)]];
 return {ans:brute([B.length,...n.slice(2)],pairs(4),e,[B.map(row=>row.z),...W.slice(2)]),density,live,groups:B.length,dropped};
}
let fixtures=0,live=0,groups=0,drops=0;
for(let i=0;i<600;i++){
 const n=Array.from({length:5},()=>1+rand(5));
 const E=G.map(([a,b])=>Array.from({length:n[a]},()=>Array.from({length:n[b]},()=>rand(7)<3?0:f(rand(9)-4))));
 const W=n.map(d=>Array.from({length:d},()=>f(rand(9)-4)));
 const Q=comp(n,E,W);assert.equal(Q.ans,brute(n,G,E,W));fixtures++;live+=Q.live;groups+=Q.groups;drops+=Q.dropped;
}
const n=[2,1,1,1,1], E=G.map(([a,b])=>Array.from({length:n[a]},()=>Array(n[b]).fill(1))),W=[[1,100],[1],[1],[1],[1]];
const Q=comp(n,E,W);assert.equal(Q.ans,0);assert.equal(Q.dropped,1);assert.equal(Q.groups,0);
assert(28*200>45*124);
console.log(JSON.stringify({fixtures,live,groups,drops,forcedCancellation:1}));
