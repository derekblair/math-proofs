"use strict";
const N=Number(process.argv[2])||15, trials=Number(process.argv[3])||40000;
if(!Number.isInteger(N)||N<7||N>24||!Number.isInteger(trials)||trials<0)throw Error('out of checked bit-mask range');
const ALL=(1<<N)-1,END=1<<(N-1);
let seed=37749801+N;
function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
const initial=[0,...Array.from({length:N-2},(_,i)=>i+1).filter(i=>i%2===0),1,
  ...Array.from({length:N-2},(_,i)=>N-2-i).filter(i=>i%2===1&&i>1),N-1];
function valid(P){return P.every((x,i)=>i===0||Math.abs(x-P[i-1])!==1);}
if(!valid(initial)||new Set(initial).size!==N)throw Error('bad baseline');
const R=initial.map((_,i)=>(i===0?0:1<<(i-1))|(i===N-1?0:1<<(i+1)));
function score(P,cap){
 const A=R.slice();
 for(let i=1;i<N;i++){
  const u=P[i-1],v=P[i];A[u]|=1<<v;A[v]|=1<<u;
 }
 const B=A.slice();let count=0;
 function conn(){
  let rem=ALL,S=1;
  while(S){rem^=S;let T=0;for(let q=S;q;q&=q-1)T|=B[31-Math.clz32(q&-q)];S=T&rem;}
  return rem===0;
 }
 function dfs(u,W){
   if(count>=cap)return;
   if(!W){if(conn())count++;return;}
   const Z=W|(1<<u);
   if(!(A[N-1]&Z))return;
   if(W!==END){
    for(let q=W&~END;q;q&=q-1){const v=31-Math.clz32(q&-q),p=A[v]&Z;if(!p||!(p&(p-1)))return;}
   }
   for(let q=A[u]&W&~(W===END?0:END);q;q&=q-1){
    const e=q&-q,v=31-Math.clz32(e);B[u]^=e;B[v]^=1<<u;dfs(v,W^e);B[u]^=e;B[v]^=1<<u;
   }
 }
 B[0]^=2;B[1]^=1;dfs(1,ALL^3);
 return count;
}
function random(){
 for(;;){
  const a=initial.slice();
  for(let i=N-2;i>=2;i--){const j=rand(i)+1;[a[i],a[j]]=[a[j],a[i]];}
  if(valid(a))return a;
 }
}
let state=initial.slice(), s=score(state,96), best=s, accepted=0, validCount=0, witness=state.slice();
console.log(JSON.stringify({N,baseline:s}));
for(let i=0;i<trials;i++){
 if(i%2000===0){state=i%4000?random():witness.slice();s=score(state,96);}
 const x=1+rand(N-2),y=1+rand(N-2);
 if(x===y)continue;
 const a=state.slice();
 if(rand(4)){
    [a[x],a[y]]=[a[y],a[x]];
 }else{
   let l=Math.min(x,y),r=Math.max(x,y);
   while(l<r){[a[l],a[r]]=[a[r],a[l]];l++;r--;}
 }
 if(!valid(a))continue;validCount++;
 const z=score(a,96);
 if(z===0||z%2)throw Error('odd count');
 if(z<best){best=z;witness=a.slice();console.log(JSON.stringify({N,i,best,witness}));if(best===2)break;}
 const heat=0.20+(1-(i%2000)/2000)*1.8;
 if(z<=s || rand(1000000)<1000000*Math.exp((s-z)/heat)){s=z;state=a;accepted++;}
}
console.log(JSON.stringify({N,trials,validCount,accepted,best,witness}));
