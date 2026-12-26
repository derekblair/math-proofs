'use strict';
const assert=require('node:assert/strict');
const all=n=>Array.from({length:n},(_,i)=>i);
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
function bip(n,edges,omit=-1){
 const G=all(n).map(()=>[]),C=all(n).map(()=>-1);
 for(const [a,b] of edges)if(a!==omit&&b!==omit){G[a].push(b);G[b].push(a);}
 for(const i of all(n))if(i!==omit&&C[i]<0){
  const Q=[i];C[i]=0;
  for(let k=0;k<Q.length;k++)for(const v of G[Q[k]]){
   if(C[v]===C[Q[k]])return false;
   if(C[v]<0){C[v]=1-C[Q[k]];Q.push(v);}
  }
 }
 return true;
}
let tests=0, bad=0, noMore2=0;
for(let n=1;n<=10;n++)for(let m=0;m<=Math.floor(n/2);m++){
 const M=all(m).map(i=>[2*i,2*i+1]);
 const L=all(n).flatMap(i=>all(n).filter(j=>j>i&&!M.some(([a,b])=>a===i&&b===j)).map(j=>[i,j]));
 function visit(k,A){
  const G=M.concat(A);
  tests++;
  if(!bip(n,G)){
   bad++;
   assert(all(n).some(i=>bip(n,G,i)));
   if(A.length<=2){
    noMore2++;
    assert.equal(A.length,2);
    assert(M.some(m=>new Set(m.concat(...A)).size===3));
   }
  }
  if(A.length===3)return;
  for(let i=k;i<L.length;i++)visit(i+1,[...A,L[i]]);
 }
 visit(0,[]);
}
let tape=0, feasible=0, best=Infinity;
for(let q=0;q<3**9;q++){
 let k=q;const E=all(3).map(()=>[]),f=all(3).map(()=>0);let cost=0;
 for(const i of all(3))for(const j of all(3)){const v=k%3;k=(k-v)/3;if(v){E[i].push(j);if(v===1)f[j]++;else cost++;}}
 tape++;
 if(f.some(x=>x>1)||E.some((row,i)=>row.length!==2||row.includes(i)))continue;
 feasible++;best=Math.min(best,cost);
}
assert.equal(tape,19683);assert.equal(best,3);
let cuts=0, steps=0;
for(let n=3;n<=13;n+=2){
 const blocks=[[0,1,2]];
 for(let i=3;i<n;i+=2)blocks.push([i,i+1]);
 const A=new Map(),f=new Map();let bill=0;
 for(const block of blocks){
  const mask=block.reduce((x,i)=>x|1<<i,0);
  for(let q=mask;q;q=(q-1)&mask){
   const next=block.filter(i=>(q>>i&1)&&q!==(1<<i)).map(i=>q^(1<<i));
   A.set(q,next);
   for(const v of next){if(f.has(v))bill++;else f.set(v,q);}
  }
 }
 assert.equal(bill,3);
 function reach(root){
  const S=new Set([root]),a=[root];
  for(let i=0;i<a.length;i++)for(const v of A.get(a[i]))if(!S.has(v)){S.add(v);a.push(v);}
  return S;
 }
 const R=new Map([...A.keys()].map(i=>[i,reach(i)]));
 const B=blocks.map(C=>C.reduce((x,i)=>x|1<<i,0));
 const states=all(1<<n).map(q=>B.map(b=>b&q).filter(Boolean));
 for(const [q,s] of states.entries()){
  const seen=new Set(s.flatMap(i=>[...R.get(i)]).filter(v=>pop(v)===1));
  assert.equal([...seen].reduce((a,b)=>a|b,0),q);
  assert(s.length<=Math.floor(n/2));cuts++;
  for(let m=q;m;m&=m-1){
   const dest=states[q^(m&-m)];
   assert(dest.every(j=>s.some(i=>R.get(i).has(j))));
   steps++;
  }
 }
}
console.log('normalized matching plus at most three arbitrary edges:',tests,'nonbipartite:',bad,'with at most two additions:',noMore2);
console.log('triangle ordered-root ternary edge controls:',tape,'feasible',feasible,'minimum wrapped',best);
console.log('three-wrap construction n=3..13 odd: cuts',cuts,'single retire transitions',steps);
console.log('PASS bounded static graph and exact monotone transition checks');
