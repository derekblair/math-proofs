'use strict';
const {makeFastPackets}=require('../grid-order');
const {survives,divs}=require('./partial');
const {literalSurvives}=require('./literal');
const {canonicalPlanes}=require('./planes');
const packet=makeFastPackets(Array.from({length:9},(_,a)=>Array.from({length:9},(_,b)=>[a,b])
 .filter(([u,b])=>u<b&&Math.floor(u/3)!==Math.floor(b/3))).flat());
const Z=Array.from({length:9},(_,i)=>i);
const E=Z.flatMap(a=>Z.filter(b=>a<b&&Math.floor(a/3)!==Math.floor(b/3)).map(b=>[a,b]));
const types=Array.from({length:4},(_,p)=>Array.from({length:4},(_,q)=>[p,q]).filter(([p,q])=>p<q)).flat();
const groups=[[5,0],[4,1],[3,2]]; // grid row type, then column type
const count=x=>{let n=0;for(;x;x&=x-1n)n++;return n;};
function axes(P){
 const G=P.map(packet);
 const axis=G.map((X,i)=>{
  if(i===2)return X.map((_,j)=>j);
  const pos=new Map(X.map((g,j)=>[JSON.stringify(g),j]));
  return X.flatMap((g,j)=>{
   const k=pos.get(JSON.stringify([g[1],g[0]]));
   if(k===undefined||k===j)throw Error('broken transpose');
   return k>j?[j]:[];
  });
 });
 return {G,axis};
}
const chartKey=(X,ijk)=>X.G.map((G,i)=>X.axis[i][ijk[i]]).reduce((a,b,i)=>a*X.G[i].length+b);
function profile(X,ijk,o){
 const W=types.map(([p,q])=>({p,q,L:[]}));
 for(let i=0;i<3;i++){
  if(i===o)continue;
  const A=X.G[i][X.axis[i][ijk[i]]];
  A.forEach((M,j)=>{
   W[groups[i][j]].L=M.map(row=>Z.filter(v=>!row.some(e=>E[e].includes(v))));
  });
 }
 return W;
}
function stripeInventory(P,cache){
 const X=axes(P),[a,b,c]=X.axis.map(A=>A.length), stats={tested:0,reused:0,primaryNegative:0,secondaryNew:0,tertiaryNew:0};
 const full=(1n<<BigInt(c))-1n;
 // Largest axis is tried first, so entire pair cylinders can be removed.
 const order=[0,1,2].sort((i,j)=>X.axis[j].length-X.axis[i].length||j-i);
 const [u,v,w]=order, size=X.axis.map(A=>A.length);
 const ijk=[0,0,0];
 const allowed=(o)=>{
  const W=profile(X,ijk,o);
  const K=canonicalPlanes(W.map(x=>x.L)).key;
  if(cache.has(K)){stats.reused++;return cache.get(K);}
  const d=survives(W,o);
  if(!d.sat||!process.env.NEGATIVE_ONLY){
   const e=literalSurvives(W,o);
   if(d.sat!==e.sat)throw Error('two independent partial solvers disagree');
  }
  cache.set(K,d.sat);stats.tested++;return d.sat;
 };
 const maskFull=(1n<<BigInt(size[u]))-1n;
 const V=Array.from({length:size[v]},()=>maskFull),W=Array.from({length:size[w]},()=>maskFull);
 const Vseen=new Set(),Wseen=new Set();
 const stripes=[];
 let open=0, firstOnly=0;
 for(let j=0;j<size[v];j++)for(let k=0;k<size[w];k++){
  ijk[v]=j;ijk[w]=k;
  if(!allowed(u)){
   stats.primaryNegative+=size[u];
   continue;
  }
  firstOnly+=size[u];
  if(!Vseen.has(j)){
   for(let i=0;i<size[u];i++){ijk[u]=i;if(!allowed(w))V[j]&=~(1n<<BigInt(i));}
   Vseen.add(j);
  }
  if(!Wseen.has(k)){
   for(let i=0;i<size[u];i++){ijk[u]=i;if(!allowed(v))W[k]&=~(1n<<BigInt(i));}
   Wseen.add(k);
  }
  const A=V[j],B=W[k], C=A&B;
  stats.secondaryNew+=size[u]-count(A);stats.tertiaryNew+=count(A)-count(C);
  open+=count(C);
  if(C)stripes.push({j,k,allowed:C});
 }
 if(stats.primaryNegative+stats.secondaryNew+stats.tertiaryNew+open!==a*b*c)throw Error('stripe count mismatch');
 return {X,charts:a*b*c,open,firstOnly,stats,axes:size,order,stripes};
}
module.exports={axes,stripeInventory,profile,chartKey};
