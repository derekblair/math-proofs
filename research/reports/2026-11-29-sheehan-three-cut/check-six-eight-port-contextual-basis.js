'use strict';
const assert=require('node:assert/strict');
function* choose(A,k,i=0,p=[]){if(!k){yield p;return;}for(let j=i;j<=A.length-k;j++)yield* choose(A,k-1,j+1,[...p,A[j]]);}
function pm(A){if(!A.length)return [[]];const a=A[0],r=[];
 for(let i=1;i<A.length;i++)for(const P of pm(A.filter((_,j)=>j!==0&&j!==i)))r.push([[a,A[i]],...P]);return r;
}
const mask=P=>P.reduce((b,[a,c])=>b|1<<a|1<<c,0);
const key=P=>P.map(z=>z.join("-")).join(",");
const test=(a,b)=>!!(a&(1<<b));
const bit=i=>1n<<BigInt(i),has=(a,i)=>!!(a&bit(i));
const parity=(a,b)=>{let p=0;for(let x=a&b;x;x&=x-1n)p^=1;return p;};
function span(n){
 const B=Array(n).fill(0n);
 function reduce(v){for(let j=0;j<n;j++)if(B[j]&&has(v,j))v^=B[j];return v;}
 return {B,reduce,rank:()=>B.filter(Boolean).length,add(v){v=reduce(v);if(!v)return false;let i=0;while(!has(v,i))i++;B[i]=v;return true;}};
}
function connected(A,B,k){
 const p=Array.from({length:k},(_,i)=>i),r=x=>p[x]===x?x:r(p[x]);let c=A.length*2;
 for(const [u,v] of [...A,...B])if(r(u)!==r(v)){p[r(u)]=r(v);c--;}
 return c===1;
}
function matrices(k){
 const V=Array.from({length:k},(_,i)=>i),arr=[],groups=new Map();
 for(let j=2;j<=k;j+=2)for(const U of choose(V,j))for(const P of pm(U)){
  const u=mask(P),i=arr.length;arr.push({P,u});
  if(!groups.has(u))groups.set(u,[]);groups.get(u).push(i);
 }
 const n=arr.length,C=span(n),L=arr.map(({P,u})=>groups.get(u).reduce((x,j)=>connected(P,arr[j].P,k)?x|bit(j):x,0n));
 for(const M of pm(V))for(const e of M){
  const me=mask([e]);let row=0n;
  for(let i=0;i<n;i++){
   const {P,u}=arr[i];if((u&me)!==me)continue;
   const Q=M.filter(x=>(mask([x])&u)===mask([x]));
   if(Q.length===P.length&&connected(P,Q,k))row|=bit(i);
  }
  C.add(row);
 }
 const K=[];
 for(let j=0;j<n;j++)if(!C.B[j]){
  let v=bit(j);
  for(let i=n-1;i>=0;i--)if(C.B[i]&&parity(C.B[i],v))v^=bit(i);
  K.push(v);
 }
 for(const v of K)assert.ok(C.B.every(r=>!parity(v,r)));
 const J=v=>{let x=0n;for(let i=0;i<n;i++)if(has(v,i))x^=L[i];return x;},image=span(n);
 K.forEach(v=>image.add(J(v)));
 return {k,n,C,K,L,J,image,ids:new Map(arr.map(({P},i)=>[key(P),i]))};
}
function treeSignature(G,E,X){
 const {k,ids}=G,n=k-2;let z=0n;
 const ports=Array.from({length:n},(_,v)=>X.flatMap((u,i)=>u===v?[i]:[]));
 for(let e=0;e<1<<E.length;e++){
  const B=E.filter((_,i)=>test(e,i)),D=Array(n).fill(2);
  const p=Array.from({length:n},(_,i)=>i),r=x=>p[x]===x?x:r(p[x]);
  for(const [u,v] of B){D[u]--;D[v]--;p[r(u)]=r(v);}
  if(D.some((d,i)=>d<0||d>ports[i].length))continue;
  function rec(u,q){
   if(u<n){for(const S of choose(ports[u],D[u]))rec(u+1,q|S.reduce((b,i)=>b|1<<i,0));return;}
   const c=Array.from({length:n},()=>[]);
   for(let j=0;j<k;j++)if(test(q,j))c[r(X[j])].push(j);
   const P=c.filter(x=>x.length).sort((a,b)=>a[0]-b[0]);assert.ok(P.every(a=>a.length===2));
   const i=ids.get(key(P));assert.ok(i!==undefined);z^=bit(i);
  }
  rec(0,0);
 }
 return z;
}
let seed=90281;function rn(m){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%m;}
function run(k,shapes,limit){
 const G=matrices(k),A=span(G.n),raw=span(G.n),V=Array.from({length:k},(_,i)=>i);
 let count=0;const basis=[];
 for(;count<limit&&A.rank()<G.image.rank();count++){
  const E=shapes[count%shapes.length],n=k-2,D=Array(n).fill(3);
  for(const [u,v] of E){D[u]--;D[v]--;}
  const P=V.slice();for(let i=k-1;i>0;i--){const j=rn(i+1);[P[j],P[i]]=[P[i],P[j]];}
  const X=Array(k);let x=0;for(let u=0;u<n;u++)for(let j=0;j<D[u];j++)X[P[x++]]=u;
  const z=treeSignature(G,E,X),y=G.J(z);
  assert.ok(G.C.B.every(r=>!parity(z,r)));
  assert.equal(G.image.reduce(y),0n);
  if(A.add(y))basis.push({E,X});
  raw.add(z);
 }
 const expected=k===6?[75,35,49,14,25]:[763,204,288,84,109];
 assert.equal(G.n,expected[0]);assert.equal(G.C.rank(),expected[1]);
 assert.equal(G.L.reduce((a,v)=>(a.add(v),a),span(G.n)).rank(),expected[2]);
 assert.equal(A.rank(),expected[3]);assert.equal(count,expected[4]);
 assert.ok(G.K.every(v=>!A.reduce(G.J(v))));
 console.log({k,coordinates:G.n,capRank:G.C.rank(),joinRank:G.L.reduce((a,v)=>(a.add(v),a),span(G.n)).rank(),rawKernel:G.K.length,capImage:G.image.rank(),treeImage:A.rank(),treeRaw:raw.rank(),count,full:G.K.every(v=>!A.reduce(G.J(v))),basis});
}
run(6,[[[0,1],[1,2],[2,3]],[[0,1],[0,2],[0,3]]],600);
run(8,[[[0,1],[1,2],[2,3],[3,4],[4,5]],[[0,1],[0,2],[0,3],[3,4],[4,5]],[[0,1],[0,2],[2,3],[0,4],[4,5]],[[0,1],[0,2],[0,3],[3,4],[3,5]]],2400);
