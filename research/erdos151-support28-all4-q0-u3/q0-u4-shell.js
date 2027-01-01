'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
const rows=JSON.parse(fs.readFileSync(process.argv[2]));assert.equal(rows.length,27);
function pop(n){let r=0;for(;n;n&=n-1)r++;return r;}
const V=n=>{const a=[];for(;n;n&=n-1)a.push(31-Math.clz32(n&-n));return a;};
const phi=[0,0,1,2,4,5,7],W=Array.from({length:8},(_,i)=>[1,4,7].reduce((s,d)=>s|1<<((i+d)%8),0));
const WT=Array.from({length:7},()=>[]);
for(let m=0;m<256;m++){
 const v=V(m);if(v.length>6)continue;
 WT[v.length].push(v.map(i=>v.reduce((a,j,k)=>a|((W[i]>>j&1)<<k),0)));
}
function match(A,N,n){
 const order=[...A.keys()].sort((a,b)=>pop(A[b]|N[b])-pop(A[a]|N[a])),P=[];
 for(const T of WT[n]){
  const TD=T.map(pop);
  function go(i,m){
   if(i===n)return true;const a=order[i];
   for(let b=0;b<n;b++)if(!(m>>b&1)&&TD[b]>=pop(A[a])&&TD[b]<=n-1-pop(N[a])&&P.every((q,h)=>{
    const v=T[b]>>q&1,k=order[h];return v?!(N[a]>>k&1):!(A[a]>>k&1);
   })){P.push(b);if(go(i+1,m|1<<b))return true;P.pop();}
   return false;
  }
  if(go(0,0))return true;
 }
 return false;
}
function run(a){
 const target=[...a].reverse(),r=target.slice(),A=Array(10).fill(0),N=Array(10).fill(0),count={nodes:0,sealed:0,delta0:0,delta1:0};
 const LIMIT=Number(process.env.LIMIT||10000000);
 let overflow=false;
 function rec(i){
  if(++count.nodes>LIMIT){overflow=true;return;}
  let U=0;
  for(let x=0;x<10;x++){
   if(x>=i){U+=phi[target[x]];continue;}
   const s=V(A[x]);
   for(const j of s){const h=A[x]&A[j];if(V(h).some(k=>A[k]&h))return;}
   const a=s.map(j=>s.reduce((v,k,t)=>v|((A[j]>>k&1)<<t),0)),
       n=s.map(j=>s.reduce((v,k,t)=>v|((N[j]>>k&1)<<t),0));
   const p=a.reduce((v,x)=>v+pop(x),0)/2,q=n.reduce((v,x)=>v+pop(x),0)/2;
   U+=Math.min(phi[s.length],s.length*(s.length-1)/2-q);
   if(p>phi[s.length]||!match(a,n,s.length))return;
  }
  if(U<48)return;
  if(i===10){count.sealed++;if(target[9]===0)count.delta0++;else if(target[9]===1)count.delta1++;if(count.sealed===1&&process.env.DUMP)fs.appendFileSync(process.env.DUMP,JSON.stringify({target,A:[...A]})+'\n');return;}
  const G=new Map();
  for(let j=i+1;j<10;j++){
   const key=r[j]+':'+A[j];if(!G.has(key))G.set(key,[]);G.get(key).push(j);
  }
  const Q=[...G.values()];
  function choices(k,left,S){
   if(overflow)return;
   if(k===Q.length){
    if(left)return;
    for(let j=i+1;j<10;j++)if(S>>j&1){r[j]--;A[i]|=1<<j;A[j]|=1<<i;}else{N[i]|=1<<j;N[j]|=1<<i;}
    rec(i+1);
    for(let j=i+1;j<10;j++)if(S>>j&1){r[j]++;A[i]^=1<<j;A[j]^=1<<i;}else{N[i]^=1<<j;N[j]^=1<<i;}
    return;
   }
   const X=Q[k];let M=0;
   for(let take=0;take<=X.length&&take<=left;take++){
    if(take&&r[X[0]]===0)break;
    choices(k+1,left-take,S|M);
    if(take<X.length)M|=1<<X[take];
   }
  }
  choices(0,r[i],0);
 }
 rec(0);return {...count,overflow};
}
for(let i=0;i<rows.length;i++){
 if(process.env.ROW!==undefined&&i!==Number(process.env.ROW))continue;
 console.log(i,JSON.stringify(rows[i]),JSON.stringify(run(rows[i])));
}
