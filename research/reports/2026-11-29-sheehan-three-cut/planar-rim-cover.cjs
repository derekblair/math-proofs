"use strict";
const A=require("node:assert/strict");
const R=n=>Array.from({length:n},(_,i)=>i), mod=(a,n)=>(a%n+n)%n;
const S=[[3,13,14],[5,8,11],[0,10,12],[1,7,9],[2,4,6]];
const P=[12,13,14,0,1,2,3,4,19,6,5,16,8,7,18,9,10,11];
const C=R(15).map(i=>15+S.findIndex(q=>q.includes(i)));
const Q=R(20).map(i=>i<15?(C[i]<17?[C[i],(i+1)%15,(i+14)%15]:[(i+14)%15,(i+1)%15,C[i]]):(i<17?S[i-15].slice().reverse():S[i-15]));
const key=(a,b)=>a<b?a+":"+b:b+":"+a;
function volt(u,v){return u===11&&v===12||u===15&&v===13?1:u===12&&v===11||u===13&&v===15?-1:0;}
function rot(q){
 const rs=R(20*q).map(i=>Q[i%20].map(v=>20*mod((i/20|0)+volt(i%20,v),q)+v));
 const edges=rs.flatMap((r,i)=>r.filter(v=>i<v).map(v=>[i,v]));
 A.equal(edges.length,30*q);
 for(const [u,v] of edges)A(rs[v].includes(u));
 return [rs,edges];
}
function faces(rs){
 const used=new Set,fs=[];
 for(let u=0;u<rs.length;u++)for(const v of rs[u]){
  if(used.has(u+':'+v))continue;
  let a=u,b=v;const f=[];
  do{const k=a+':'+b;A(!used.has(k));used.add(k);f.push(a);
   const q=rs[b],c=q[(q.indexOf(a)+1)%q.length];a=b;b=c;
  }while(a!==u||b!==v);
  fs.push(f);
 }
 return fs;
}
const [bE,bG]=rot(1),fm=faces(bE);
const fv=fm.map(p=>p.reduce((s,x,i)=>s+volt(x,p[(i+1)%p.length]),0));
A.deepEqual(fv.slice().sort((x,y)=>x-y),[-1,0,0,0,0,0,0,0,0,0,0,1]);
A(fm[fv.indexOf(1)].every(x=>!fm[fv.indexOf(-1)].includes(x)));
let intervals=0;
for(let s=0;s<15;s++)for(let k=1;k<15;k++){
 ++intervals;
 const S0=R(k).map(j=>(s+j)%15),parts=S.map(pp=>pp.filter(i=>S0.includes(i)).length);
 const split=parts.filter(i=>i===1||i===2).length;
 const size=k+parts.filter(i=>i>=2).length;
 A(split>=1);
 if(split===1&&size>1&&size<19)
  A((s===13&&k===2)||(s===0&&k===13));
}
let baseCuts=0;
for(let M=1;M<(1<<19);M++){
 const edges=bG.filter(([u,v])=>(M>>u&1)!==(M>>v&1)).length;
 if(edges<=3){
   const V=R(20).filter(i=>M>>i&1),comp=R(20).filter(i=>!(M>>i&1));
   const shore=V.length<comp.length?V:comp;
   A(shore.length===1||shore.join(',')==="13,14,15");++baseCuts;
 }
}
A.equal(baseCuts,21);
let nLifts=0, nMoves=0;
for(const q of [2,3,4,5,6,7,8,12,16,24,32,64]){
 const [rs,Ed]=rot(q),F=faces(rs);
 A.equal(F.length,10*q+2);
 const ori=q>4?[0,1,3,5,(1<<Math.min(q,8))-1]:R(1<<q);
 const rim=R(q).flatMap(j=>R(15).map(i=>20*j+(i+12)%15));
 const labels=rim.map(u=>rs[u].find(v=>v%20>=15));
 const ds=new Set(labels.map((u,i)=>u+":"+labels[(i+1)%labels.length]));
 A.equal(ds.size,15*q);
 A(labels.every((u,i)=>u!==labels[(i+1)%labels.length]));
 const EG=new Set(Ed.map(([a,b])=>key(a,b)));
 for(const mask of ori){
  const V=R(q).flatMap(j=>((j<8&&((mask>>j)&1))?P:R(15).map(i=>(i+12)%15)).map(u=>20*j+u));
  const seen=new Set(V),used=new Set(V.map((u,i)=>key(u,V[(i+1)%V.length])));
  A.equal(seen.size,V.length);A.equal(used.size,V.length);
  A([...used].every(x=>EG.has(x)));A(rim.every(x=>seen.has(x)));
  const losses=rim.filter((u,i)=>!used.has(key(u,rim[(i+1)%rim.length])));
  const k=R(Math.min(q,8)).filter(j=>mask>>j&1).length;
  A.equal(losses.length,3*k);
  const chords=Ed.filter(([u,v])=>seen.has(u)&&seen.has(v)&&!used.has(key(u,v))).length;
  A.equal(chords,6*k);++nMoves;
 }
 ++nLifts;
}
console.log(JSON.stringify({baseFaces:fm,faceVoltages:fv,baseCuts,intervals,nLifts,nMoves}));