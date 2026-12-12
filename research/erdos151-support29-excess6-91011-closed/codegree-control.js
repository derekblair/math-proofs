'use strict';
const assert=require('node:assert/strict');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
const wide=x=>{let ys=[];for(;x;x&=x-1)ys.push(31-Math.clz32(x&-x));return ys;};
function test(d,a,n,H,L,M){
 for(let u=0;u<a.length;u++){
  if(pop(a[u])>d[u])return false;
  for(const v of wide(a[u]&~((1<<(u+1))-1))){
   const c=a[u]&a[v],k=pop(c),h=(H[u]||0)>>v&1,isLo=L[u]>>v&1,mid=(M[u]||0)>>v&1,upper=h?4:isLo?2:3;
   if(k>upper)return false;
   const pa=a[u]&~(a[v]|n[v]),pb=a[v]&~(a[u]|n[u]),du=d[u]-pop(a[u]),dv=d[v]-pop(a[v]),need=(h||isLo||mid?upper:2)-k;
   if(need>du+Math.min(pop(pa),dv)||need>dv+Math.min(pop(pb),du))return false;
   for(const w of wide(c))if(a[w]&c)return false;
  }
 }
 return true;
}
function check(parts,N,exhaustive){
 const V=parts.flatMap((m,k)=>Array(m).fill(k)),s=V.length,ALL=(1<<s)-1;
 const adj=V.map((x,i)=>V.reduce((m,y,j)=>m|(x!==y?1<<j:0),0)),d=adj.map(pop),E=[];
 for(let i=0;i<s;i++)for(const j of wide(adj[i]))if(i<j)E.push([i,j,pop(adj[i]&adj[j])]);
 let state=311;
 function step(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state>>>12&1;}
 for(let q=0;q<N;q++){
  const a=Array(s).fill(0),H=a.slice(),L=a.slice(),M=a.slice(),n=V.map((_,i)=>((q&1)?ALL^adj[i]:1<<i));
  for(let i=0;i<E.length;i++){
   const [u,v,k]=E[i];
   if(!(exhaustive?q>>i&1:step()))continue;
   a[u]|=1<<v;a[v]|=1<<u;
   if(k===4||q%5!==0){const T=[L,M,H][k-2];T[u]|=1<<v;T[v]|=1<<u;}
  }
  assert(test(d,a,n,H,L,M),String([parts,q]));
 }
 return N;
}
const a=check([2,2,2],4096,true),b=check([2,3,4],2048,false),c=check([4,4,4],2048,false);
assert(!test([1,1],[2,1],[1,2],[0,0],[2,1],[0,0])); // insufficient common witnesses
const A=[14,13,11,7],N=[1,2,4,8],O=[0,0,0,0],L=A.slice();
assert(!test([3,3,3,3],A,N,O,L,O)); // K4 in the known positives
console.log('PASS exact codegree partial checks',a,b,c,'two negative controls');
