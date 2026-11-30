"use strict";
const pop=x=>{let r=0;for(;x;x&=x-1)r++;return r};
const bits=function*(x){for(;x;x&=x-1)yield 31-Math.clz32(x&-x)};
function replay(n){
const M=(1<<n)-1,sz=Array.from({length:M+1},(_,x)=>pop(x));
const E=[],P=Array(n).fill(0);for(let b=1;b<n;b++)for(let a=0;a<b;a++)E.push([a,b]);
let ps=0,ideals=0,pointwise=0,weighted=0,gaps=0,tight=0;
function test(){
 for(let i=0;i<n;i++)for(const j of bits(P[i]))if(P[j]&~P[i])return;
 ps++; const conf=new Uint8Array(M+1),last=new Uint8Array(M+1),e=new Float64Array(M+1),tail=e.slice();
 const sets=[]; conf[0]=1;e[0]=1;
 for(let I=0;I<=M;I++){
   if(I && [...bits(I)].some(i=>P[i]&~I))continue;conf[I]=1;sets.push(I);
   for(const v of bits(I))if(conf[I^(1<<v)]){last[I]|=1<<v;e[I]+=e[I^(1<<v)];}
 }
 ideals+=sets.length; tail[M]=1;
 for(const I of [...sets].reverse()) for(const v of bits(M^I)){
   if((P[v]&I)===P[v])tail[I]+=tail[I|(1<<v)];
 }
 const h=Array(n).fill(0),t=e[M];
 for(const I of sets)for(const v of bits(last[I]))h[v]+=sz[I]*e[I^(1<<v)]*tail[I];
 let w=Math.max(...sets.map(x=>sz[last[x]]));const H=[0,...h.slice().sort((a,b)=>a-b),(n+1)*t];
 const G=Math.max(...H.slice(1).map((v,i)=>v-H[i]));gaps++;
 if((G-t)*(n+2*w)>2*n*(w-1)*t)throw [P,w,G,t];
 if(w>1&&(G-t)*(n+2*w)===2*n*(w-1)*t){
   tight++;if(n%(2*w))throw Error("nonmultiple equality");
   const d=n/2;const sorted=h.map((v,i)=>[v,i]).sort((a,b)=>a[0]-b[0]);
   const D=sorted.slice(0,d).reduce((m,[,i])=>m|(1<<i),0),U=M^D, a=sz[last[D]],R=n/(2*w);
   if(a!==w||[...bits(U)].some(i=>(P[i]&D)!==D))throw Error("incorrect ordinal sum");
   for(const X of [D,U]){
     const B=[...bits(X)].filter(i=>[...bits(X)].every(j=>!(P[j]>>i&1)));
     if(B.length!==w)throw Error("wrong width");
     let seen=0;
     for(const v of B){const Q=(P[v]|1<<v)&X;if(Q&seen||sz[Q]!==R)throw Error("bad chains");seen|=Q;
       for(const u of bits(Q))for(const z of bits(Q))if(u<z&&!(P[z]>>u&1))throw Error("not a chain");
     }
     if(seen!==X)throw Error("not a partition");
   }
 }
 for(const D of sets){
   if(!D)continue;
   const d=sz[D], A=last[D], U=M^D;
   let a1=0,a2=0,ht=0;
   for(const v of bits(A)){a1+=e[D^(1<<v)]*h[v];a2+=h[v];}
   for(const v of bits(D))ht+=h[v];
   if(d*a1+e[D]*a2<2*e[D]*ht)throw Error("rank moment inequality");
   weighted++;
   for(const I of sets){
     let lhs=0,rhs=0;
     for(const v of bits(last[I]&(A|U)))lhs+=e[I^(1<<v)];
     for(const v of bits(A&I))rhs+=e[D^(1<<v)];
     if(sz[I]*lhs*e[D] < sz[I&U]*e[I]*e[D]+d*rhs*e[I])throw Error("pointwise inequality");
     pointwise++;
   }
 }
}
function gen(i){
 if(i===E.length){test();return;}
 const [u,v]=E[i];gen(i+1);P[v]|=1<<u;gen(i+1);P[v]^=1<<u;
}
gen(0);return {n,ps,ideals,pointwise,weighted,gaps,tight};
}
for(let n=1;n<=6;n++) console.log(JSON.stringify(replay(n)));
