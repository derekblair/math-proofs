'use strict';
const seq=n=>Array.from({length:n},(_,i)=>i);
const ek=(u,v)=>Math.min(u,v)+':'+Math.max(u,v);
const red=n=>seq(n).map(i=>[i,(i+1)%n]);
const adj=(n,E)=>{const a=seq(n).map(()=>[]);for(const [i,j] of E){a[i].push(j);a[j].push(i)}return a;};
function lift(n,M,S){
 if(!S.size||n%2)throw Error('bad data');
 const s=S.size,K=n/2+2*s,path=[],H=[];
 let nv=n,id=0;const P=[],inner=[],ports=[];
 for(let v=0;v<n;v++){
   H.push(v);if(!S.has(v))continue;
   const a=nv++,I=seq(2+(id===0?n/2:0)).map(()=>nv++),b=nv++;
   ++id;H.push(a,...I,b);P.push([a,...I,b]);inner.push(...I);ports.push(a,b);
 }
 if(inner.length!==K)throw Error('capacity');
 const stubs=seq(n).concat(ports.flatMap(x=>[x,x]));
 const pairs=seq(K).map(j=>[stubs[j],stubs[j+K]]);
 if(pairs.some(([a,b])=>a===b))throw Error('loop');
 const R=H.map((x,i)=>[x,H[(i+1)%nv]]), r=new Set(R.map(e=>ek(...e)));
 const assignment=Array(K).fill(-1);
 function augment(p,used){
   for(let j=0;j<K;j++)if(!used.has(j)&&pairs[p].every(x=>!r.has(ek(x,inner[j])))){
     used.add(j);
     if(assignment[j]===-1||augment(assignment[j],used)){assignment[j]=p;return true}
   }return false;
 }
 for(let p=0;p<K;p++)if(!augment(p,new Set()))throw Error('Hall');
 const F=M.concat(assignment.flatMap((p,j)=>pairs[p].map(x=>[x,inner[j]])));
 const G=R.concat(F), forcing=P.flatMap(h=>h.slice(1).map((x,j)=>[h[j],x]));
 if(new Set(G.map(e=>ek(...e))).size!==G.length||adj(nv,G).some(a=>a.length!==4))throw Error('quartic');
 const h=new Set(inner), survives=F.filter(([i,j])=>!h.has(i)&&!h.has(j));
 if(survives.length!==M.length||survives.some(([i,j])=>i>=n||j>=n))throw Error('residual');
 return {nv,G,H,F,P,forcing};
}
let visits=0;
function cycles(n,E,F){
 const Q=adj(n,E),W=adj(n,F),res=[];
 const used=new Uint8Array(n);used[0]=1;
 function visit(P){
   visits++;
   const u=P.at(-1),v=P.at(-2);
   if(P.length===n){
     if(P[1]<u&&Q[u].includes(0)&&W[u].every(w=>w===v||!w)&&W[0].every(w=>w===u||w===P[1]))res.push(P);
     return;
   }
   for(const x of Q[u])if(!used[x]&&(P.length===1||W[u].every(y=>y===v||y===x))){
     used[x]=1;visit(P.concat(x));used[x]=0;
   }
 }
 visit([0]);return res;
}
const sig=C=>C[1]<C.at(-1)?C.join(','):[C[0],...C.slice(1).reverse()].join(',');
let seed=10291,r=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
function matching(n){
 const p=seq(n);for(let f=0;f<500;f++){
  for(let i=n-1;i>0;i--){const j=r(i+1);[p[i],p[j]]=[p[j],p[i]];}
  const A=seq(n/2).map(i=>[p[2*i],p[2*i+1]]);
  if(A.every(([i,j])=>Math.abs(i-j)!==1&&Math.abs(i-j)!==n-1))return A;
 }
 throw Error('sample');
}
let queries=0,rank=0,unique=0;
for(let t=0;t<230;t++){
 const n=4+2*r(5), M=matching(n),S=new Set(seq(1+r(Math.min(n,5))).map(()=>r(n)));
 const X=lift(n,M,S),core=cycles(n,red(n).concat(M),[...S].map(u=>[u,(u+1)%n])).map(sig).sort();
 const full=cycles(X.nv,X.G,X.forcing).map(C=>sig(C.filter(x=>x<n))).sort();
 if(core.length!==full.length||core.some((x,i)=>x!==full[i]))throw Error('bijection');
 queries++;rank+=core.length;if(core.length===1)unique++;
}
const X=lift(4,[[0,2],[1,3]],new Set([0,1]));
const only=cycles(X.nv,X.G,X.forcing),all=cycles(X.nv,X.G,[]);
if(only.length!==1||all.length<2)throw Error('K4 witness');
console.log({queries,markedHamiltonCount:rank,unique,visits,explicit:{n:X.nv,H:X.H,F:X.F,P:X.P,protected:only.length,total:all.length}});

for(const times of [1,2,3,7]){
 const H=X.H.slice(),P=X.P.map(a=>a.slice()),F=X.F.map(a=>a.slice());let n=X.nv;
 for(let j=0;j<P.length;j++)for(let k=0;k<times;k++){
  const b=seq(5).map(()=>n++),loc=P[j][0];
  H.splice(H.indexOf(loc)+1,0,...b);P[j].splice(1,0,...b);
  for(let i=0;i<5;i++)F.push([b[i],b[(i+2)%5]]);
 }
 const E=H.map((x,i)=>[x,H[(i+1)%H.length]]).concat(F);
 if(adj(n,E).some(a=>new Set(a).size!==4))throw Error('padding quartic');
 const want=P.flatMap(a=>a.slice(1).map((x,i)=>[a[i],x]));
 if(cycles(n,E,want).length!==1)throw Error('arbitrary long protected');
}
console.log({paddedLengths:[24,34,44,84]});