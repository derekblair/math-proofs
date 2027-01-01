'use strict';
const assert=require('node:assert/strict');
const W=[720,480,448,640,257,514,7,15,534,297];
const W10=[240,240,960,960,771,771,15,15,60,60];
const ar=n=>Array.from({length:n},(_,i)=>i), pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
const H=ar(10).filter(i=>pop(W[i])===4), O=ar(10).filter(i=>pop(W[i])<4);
const edge=(G,i,j)=>G[i]>>j&1;
const cyc=(i,j)=>Math.abs(i-j)===1||Math.abs(i-j)===4;
for(const i of ar(10))for(const j of ar(10))assert.equal(!!edge(W10,i,j),[1,4].includes(([0,3,1,4,2][Math.floor(i/2)]-[0,3,1,4,2][Math.floor(j/2)]+5)%5)||false);
assert(O.every(i=>H.filter(j=>edge(W,i,j)).length===2));
assert.equal(new Set(O.map(i=>H.filter(j=>edge(W,i,j)).join(','))).size,5);
const aligns=[];
function perms(P){
 if(P.length===5){aligns.push(P.slice());return;}
 for(const z of H)if(!P.includes(z)&&P.every((w,i)=>!!edge(W,z,w)===cyc(i,P.length)))perms(P.concat(z));
}
perms([]);assert.equal(aligns.length,10);
// IDs A,B,C=0,1,2; X=3..7, Y=8..12; X pool U=13..17, Y pool V=18..22, modulo the partial bijection.
const local=[], survivors=[];const seen=new Set();let checks=0, conflicts=0, exactBound=0,balance=0,outside=0;
function take(P,Q,L){
 checks++;if(P===aligns[0]&&Q===aligns[0])seen.add(L.join(','));
 const A=Array(23).fill(0), N=A.slice();
 function sign(i,j,v){
  if(i===j)return !v;
  const U=v?A:N,V=v?N:A;
  if(edge(V,i,j))return false;
  U[i]|=1<<j;U[j]|=1<<i;return true;
 }
 const mapX=O.map((_,i)=>13+i),mapY=L.map((x,i)=>x>=0?13+x:18+i);
 const TX=ar(10).map(i=>H.includes(i)?3+P.indexOf(i):mapX[O.indexOf(i)]);
 const TY=ar(10).map(i=>H.includes(i)?8+Q.indexOf(i):mapY[O.indexOf(i)]);
 for(const i of ar(10))for(const j of ar(10))if(i<j){
  if(!sign(TX[i],TX[j],edge(W,i,j))||!sign(TY[i],TY[j],edge(W,i,j))){conflicts++;return;}
 }
 for(const i of ar(10)){assert(sign(0,3+i,1)&&sign(i<5?1:2,3+i,1));}
 for(const i of ar(5))for(const j of ar(5))assert(sign(3+i,8+j,cyc(i,j)));
 for(const i of ar(5)){assert(sign(1,mapX[i],1)&&sign(2,mapY[i],1));}
 assert(ar(10).every(i=>pop(A[3+i])===8));
 function chartFor(v){
  const j=v<8?1:2;
  const C=ar(23).filter(k=>edge(A,v,k));
  const d=C.map(w=>pop(A[v]&A[w]));
  if(d.some((k,i)=>k<2||k>4||(k===4)!==(C[i]===0||C[i]===j)))return false;
  const e=(w)=>C.filter((u,i)=>d[i]===2&&edge(A,u,w)).length;
  if(e(0)!==e(j)){balance++;return false;}
  return true;
 }
 if(!ar(10).every(i=>chartFor(3+i))){exactBound++;return;}
 const noHigh=[[48,144,96,192,67,133,28,42],[40,80,224,193,130,5,14,28],[168,112,224,65,130,7,14,21],[56,112,224,193,131,7,14,28]];
 const U=[...mapX,...mapY].filter((j,i,X)=>X.indexOf(j)===i);
 assert.equal(U.length,5);
 let lowLinks=0;
 for(const u of U)for(const v of U)if(u<v&&edge(A,u,v)){
  lowLinks++;assert.equal(pop(A[u]),7);assert.equal(pop(A[v]),7);assert.equal(pop(A[u]&A[v]),2);
 }
 assert.equal(lowLinks,1);
 let bad=false;
 for(const i of U){
  const X=ar(23).filter(j=>edge(A,i,j)).sort((u,v)=>+(v<13)-+(u<13));
  if(X.length>8){bad=true;break;}
  const T=[];
  const types=X.map(j=>j<13?pop(A[i]&A[j]):0);
  if(!noHigh.some(W=>{
   function go(a,used){
    if(a===X.length)return true;
    for(let j=0;j<8;j++)if(!(used>>j&1)&&(!types[a]||pop(W[j])===types[a])&&T.every((k,z)=>edge(A,X[a],X[z])?edge(W,j,k):edge(N,X[a],X[z])?!edge(W,j,k):true)){
     T.push(j);if(go(a+1,used|1<<j)){T.pop();return true;}T.pop();
    }
    return false;
   }
   return go(0,0);
  })){bad=true;break;}
 }
 if(bad){outside++;return;}
 survivors.push([P,Q,L]);
}
function walks(P,Q,L,U){
 if(L.length===5){take(P,Q,L);return;}
 walks(P,Q,L.concat(-1),U);
 for(let v=0;v<5;v++)if(!(U>>v&1))walks(P,Q,L.concat(v),U|1<<v);
}
for(const P of aligns)for(const Q of aligns)walks(P,Q,[],0);
assert.equal(checks,154600);
const alt=new Set();
for(let S=0;S<32;S++)for(let T=0;T<32;T++)if(pop(S)===pop(T)){
 const src=ar(5).filter(i=>S>>i&1),dst=ar(5).filter(i=>T>>i&1),L=Array(5).fill(-1);
 function pair(k,used){
  if(k===src.length){alt.add(L.join(','));return;}
  for(let j=0;j<dst.length;j++)if(!(used>>j&1)){L[src[k]]=dst[j];pair(k+1,used|1<<j);L[src[k]]=-1;}
 }
 pair(0,0);
}
assert.deepEqual([...alt].sort(),[...seen].sort());assert.equal(alt.size,1546);
assert.deepEqual([conflicts,exactBound,balance,outside,survivors.length],[90000,64560,0,40,0]);
console.log('PASS two independent generators agree on every one of 1546 partial bijections');
console.log(JSON.stringify({checks,conflicts,exactBound,balance,outside,survivors:survivors.length}));
if(survivors.length)console.log(JSON.stringify(survivors.slice(0,3)));
