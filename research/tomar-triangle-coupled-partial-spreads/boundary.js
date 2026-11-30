'use strict';
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
const labels=[3,5,6,9,10,12];
const comps=[3,5,9];
const fs=require('node:fs');
function existsMatching(rows,allowed){
 if(!rows.length)return true;
 const ord=rows.slice().sort((a,b)=>pop(a&allowed)-pop(b&allowed));
 function visit(i,remain){
  if(i===ord.length)return true;
  let next=ord[i]&remain;
  while(next){const b=next&-next;next^=b;if(visit(i+1,remain^b))return true;}
  return false;
 }
 return visit(0,allowed);
}
function makePlan(fixed,data){
 if(fixed.length!==12)throw Error('wrong fixed 0022 size');
 const F=fixed.map((l,i)=>{
  const zero=l.filter(x=>x<8),depth=l.filter(x=>x>=24&&x<36).map(x=>x-24);
  if(zero.length!==2||depth.length!==2)throw Error('0022 incidence');
  return {id:1<<i,z:zero.reduce((z,x)=>z|(1<<x),0),d:depth.reduce((z,x)=>z|(1<<x),0)};
 });
 const U=comps.map(s=>labels.reduce((u,t,j)=>t!==s&&t!==(15^s)?u|(3<<(2*j)):u,0));
 const C=U.map(u=>{
  const arr=F.filter(x=>(x.d&u)===x.d);if(arr.length!==8)throw Error('eligible 0022 count');
  const subsets=[];
  function rec(i,id,z,d){
   if(i===arr.length){subsets.push({id,z:255^z,d:u^d,n:pop(id)});return;}
   rec(i+1,id,z,d);const q=arr[i];
   if(!(q.z&z)&&!(q.d&d))rec(i+1,id|q.id,z|q.z,d|q.d);
  }
  rec(0,0,0,0);return subsets.sort((a,b)=>a.n-b.n||a.id-b.id);
 });
 const desc=data.map(row=>{
  if(row.kind==='1111')return {clique:row.points};
  const [z,d,p,q]=row.points;
  const j=labels.indexOf(d>>1);if(j<0)throw Error('wrong depth label');
  return {z,d:2*j+(d&1),p,q};
 });
 const missing=labels.flatMap(s=>[s,s]).map(s=>[0,1,2,3].filter(i=>!(s>>i&1)));
 function active(A,chosen) {
  const ch=new Set(chosen), masks=Array.from({length:12},()=>new Uint16Array(8));let single=0;
  for(const [i,v] of desc.entries())if(A[i]||ch.has(i)){
   if(v.clique){for(const p of v.clique)single|=1<<p;}
   else masks[v.d][v.z]|=(1<<v.p)|(1<<v.q);
  }
  const domains=[];
  for(const [idx,subsets] of C.entries()){
   const d=[];
   for(const su of subsets){
    const depths=Array.from({length:12},(_,i)=>i).filter(i=>su.d>>i&1);
    const zrows=[],srows=[[],[],[],[]];
    for(const i of depths){
     let a=0,b=0;
     for(let j=0;j<8;j++)if((su.z>>j&1)&&masks[i][j]){a|=1<<j;b|=masks[i][j];}
     zrows.push(a);
     for(const p of missing[i])srows[p].push((b>>(4*p))&15);
    }
    if(!existsMatching(zrows,su.z))continue;
    let ok=true;
    for(let p=0;p<4;p++){
     if(srows[p].length+su.n!==4)throw Error('balance');
     for(let i=0;i<su.n;i++)srows[p].push((single>>(4*p))&15);
     if(!existsMatching(srows[p],15)){ok=false;break;}
    }
    if(ok)d.push(su);
   }
   if(!d.length)return {ok:false,reason:idx,domains:[...domains.map(v=>v.length),0]};
   domains.push(d);
  }
  const no2=(a,b)=>pop(a.id&b.id)<=1;
  for(const a of domains[0])for(const b of domains[1])if(no2(a,b))for(const c of domains[2])
    if(a.n+b.n+c.n<=11&&no2(a,c)&&no2(b,c))return {ok:true,domains:domains.map(v=>v.length)};
  return {ok:false,reason:3,domains:domains.map(v=>v.length)};
 }
 return {active};
}
module.exports={makePlan,existsMatching};
