"use strict";
const A=require("node:assert/strict");
const R=n=>Array.from({length:n},(_,i)=>i);
const w=[0,3,4,0,2,3,6,2,5,0,1,2,4,6,1,4,5,1,3,5,6],n=w.length,m=n/3,N=n+m;
const E=w.flatMap((c,i)=>[[i,(i+1)%n],[i,n+c]]),G=R(N).map(()=>[]),sites=R(m).map(()=>[]);
w.forEach((c,i)=>sites[c].push(i));
const key=(u,v)=>u<v?u+":"+v:v+":"+u;
const Id=new Map;
E.forEach(([a,b],i)=>{G[a].push(b);G[b].push(a);Id.set(key(a,b),i);});
const elig=R(n).map(()=>R(1<<m).fill(0)),dom=R(n).map(()=>R(1<<m).fill(0)),bad=R(n).map(()=>R(1<<m).fill(0));
const extreme=R(n).fill(0),witness=R(n).map(()=>null);
const classes=R(n).map(()=>R(1<<m).fill(0));
const d0=R(n).fill(0),a1=R(n).fill(0),def1=R(n).fill(0);
let cycles=0,masks=0,dominators=0;

function scan(P,S){
 ++cycles;
 let a0=0,code=0,live=0,inactive2=0,eligible=true,radical=true,b=0;
 for(let c=0;c<m;c++){
  const active=S>>(n+c)&1,missed=sites[c].filter(x=>!(S>>x&1)).length;
  if(active){
   live|=1<<c;
   A(missed<=1);
   if(!missed){++a0;code|=1<<c;radical=false;}
  }else if(missed>=2){eligible=false;inactive2|=1<<c;}
  else{radical=false;b+=missed;}
 }
 
 const inCycle=new Set(P.map((x,i)=>Id.get(key(x,P[(i+1)%P.length]))));
 const arcs=P.map((x,i)=>Id.get(key(x,P[(i+1)%P.length]))).filter(x=>!(x%2)).map(x=>x/2);
 if(a0===0)for(let j=inactive2;;j=(j-1)&inactive2){for(const a of arcs)classes[a][live|j]^=1;if(j===0)break;}
 if(!eligible&&!radical)return;
 let cl=0,un=0,ur=0;
 for(let i=0;i<E.length;i++){
   const [u,v]=E[i];if(!(S>>u&1)&&!(S>>v&1)){++un;ur+=!(i%2);}
   else if(!inCycle.has(i)&&(S>>u&1)&&(S>>v&1))++cl;
 }
 if(radical)for(const i of arcs){++extreme[i];if(!witness[i])witness[i]=P.slice();}
 if(eligible){
   A.equal(P.length,3*m+a0-b);A.equal(un,b+ur);A.equal(cl,2*a0-b+ur);
   if(!un){++dominators;A.equal(cl,2*a0);}
   for(const i of arcs){
     ++elig[i][code];++(un?bad:dom)[i][code];
     if(a0===0&&un){++d0[i];A(ur>0);}
     if(a0===1&&!ur){++a1[i];if(b===1)++def1[i];else A.equal(b,0);}
   }
 }
}
function rec(p,S,start){
 for(const v of G[p.at(-1)]){
   if(v===start&&p.length>2&&p[1]<p.at(-1))scan(p,S);
   else if(v>start&&!(S>>v&1)){p.push(v);rec(p,S|(1<<v),start);p.pop();}
 }
}
for(let i=0;i<N;i++)rec([i],1<<i,i);
for(let i=0;i<n;i++){
 A.equal(extreme[i]%2,1);
 for(let x=0;x<(1<<m);x++){
   ++masks;A.equal(classes[i][x],1);A.equal(elig[i][x]%2,0);A.equal(dom[i][x]+bad[i][x],elig[i][x]);
 }
}
console.log(JSON.stringify({cycles,marks:n,parityBins:masks,dominators,
  mark0:{extreme:extreme[0],extremePath:witness[0],zero:{all:elig[0][0],dom:dom[0][0],bad:bad[0][0]},def1:def1[0],oneActiveFullCleanRim:a1[0],
  oddBadSets:bad[0].map((v,i)=>v%2?i:null).filter(v=>v!==null)},
  extremeMin:Math.min(...extreme),extremeMax:Math.max(...extreme),zeroBadMin:Math.min(...d0)}));

const spikeW=[4,2,3,5,2,0,1,6,0,3,4,5,6,3,1,2,6,4,1,5,0],p=[0,25,10,11,12,13,24,2,3,4,23,15,16,17,18,22,6,7,8,21,20],miss=[1,5,9,14,19],L=spikeW.length,port=[0,25,10,11,12,13,24,2,3,4,23,15,16,17,18,22,6,7,8,21,20].filter(x=>x>=21).map(x=>x-21);
const uq=new Set(spikeW.map((x,i)=>key(x,spikeW[(i+1)%L])));
A.equal(uq.size,L);A(spikeW.every((x,i)=>x!==spikeW[(i+1)%L]));
A.equal(p.length,L);A.equal(new Set(p).size,p.length);
const V=new Set(p),PP=new Set(p.map((i,k)=>key(i,p[(k+1)%p.length])));
const SE=spikeW.flatMap((x,i)=>[[i,(i+1)%L],[i,L+x]]);
const check=new Set(SE.map(([u,v])=>key(u,v)));
A([...PP].every(e=>check.has(e)));
const chord=SE.filter(([u,v])=>V.has(u)&&V.has(v)&&!PP.has(key(u,v)));
const uncovered=SE.filter(([u,v])=>!V.has(u)&&!V.has(v));
A.deepEqual(chord,[[17,25]]);A.deepEqual(uncovered,[[19,26]]);
const O=miss.map(i=>spikeW[i]).filter(c=>port.includes(c));A.equal(O.length,4);
const sub=new Set;
for(const i of miss){
  const c=spikeW[i];
  for(const j of [(i+1)%L,(i+L-1)%L])if(O.includes(c)&&O.includes(spikeW[j]))sub.add(key(c,spikeW[j]));
}
A.equal(sub.size,6);
console.log(JSON.stringify({sharp:{active:port.length,ordinary:O,internal:sub.size,chord,uncovered},booleanSubsetBins:21*128}));