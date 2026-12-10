"use strict";
function need(x,s){if(!x)throw Error(s);}
function spectralOK(q,d,s){
 q=BigInt(q);d=BigInt(d);s=BigInt(s);
 const n=d*d+s*d,v=q*q+q+1n;if(n>v)return false;
 const t=d*q-n;if(t<=0n)return true;
 return t*t*v*v<=q*q*q*(v-n)*(v-n);
}
function numeric(){
 let cases=0,window=0,far=0,obstructions=0; 
 for(let s=0;s<=24;s++)for(const d of [49*(s+2)**2,49*(s+2)**2+1,2*49*(s+2)**2+1]){
  const g0=Math.floor(s/2), cut=d*d-2*d-4*(s+8);
  const vals=new Set([d-1,4*d-1,4*d,4*d+1,cut-1,cut,cut+1,d*d-2*d,d*d-2*d+1,d*d-1,d*d,d*d+1]);
  for(let g=-3;g<3*s+50;g++)vals.add(d+g);
  let seed=51451781;
  for(let i=0;i<500;i++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;const a=seed/4294967296;vals.add(Math.floor(a*d*d));}
  for(const q of vals)if(q>=2){cases++; const ok=spectralOK(q,d,s);if(q>=d+g0&&q<=d+s)window+=Number(ok);else if(q>=cut)far+=Number(ok);else {need(!ok,"midrange feasible "+[d,s,q]);obstructions++;}}
 }
 return {cases,window,far,obstructions};
}
function geometry(q,ir){
 const even=!!ir, add=even?(a,b)=>a^b:(a,b)=>(a+b)%q;
 function times(a,b){
  if(!even)return (a*b)%q;
  let p=0;while(b){if(b&1)p^=a;b>>=1;a<<=1;if(a&q)a^=ir;}return p;
 }
 function dot(a,b){let v=0;for(let i=0;i<3;i++)v=add(v,times(a[i],b[i]));return v;}
 const P=[];for(let a=0;a<q;a++)for(let b=0;b<q;b++)P.push([1,a,b]);for(let b=0;b<q;b++)P.push([0,1,b]);P.push([0,0,1]);
 const v=P.length, abs=[], lines=P.map((p,i)=>{if(!dot(p,p))abs.push(i);return P.map((t,j)=>dot(t,p)?-1:j).filter(j=>j>=0);});
 for(const line of lines)need(line.length===q+1,"line size");
 const seen=new Set();for(const l of lines)for(let i=0;i<l.length;i++)for(let j=i+1;j<l.length;j++){const a=l[i]*v+l[j];need(!seen.has(a),"repeat pair");seen.add(a);}
 need(seen.size===v*(v-1)/2,"all pairs");need(abs.length===q+1,"absolute line/conic size");
 return {P,abs,lines,v};
}
function fieldControls(){
 const out=[];
 for(const [q,ir] of [[4,7],[8,11],[16,19],[32,37]]){
  const {abs,lines,v}=geometry(q,ir), p=abs[0], L=lines.findIndex(l=>l.join()===abs.join());
  need(L!==p&&L>=0,"even special lines");
  const pencil=[L,p,...lines.map((l,i)=>l.includes(p)?i:-1).filter(i=>i>=0&&i!==L&&i!==p)];
  for(let s=1;s<=Math.min(7,q-1);s++){
   const r=s+1,d=q-s, F=new Set(pencil.slice(0,r).flatMap(i=>lines[i]));
   const R=Array.from({length:v},(_,i)=>i).filter(i=>!F.has(i));
   const counts=lines.map(line=>line.filter(i=>F.has(i)).length), delta=Math.min(...R.map(i=>q+1-counts[i]));
   const pairIn=[...F].reduce((t,i)=>t+counts[i]*(counts[i]-1)/2,0), goal=r*(q*q+(1+(r-1)**2)*q)/2;
   need(F.size===r*q+1&&R.length===d*q&&delta>=d&&pairIn>=goal,"even construction");
   out.push({q,s,d,delta,removed:F.size,pairIn,goal});
  }
 }
 let odd=0,perturbed=0,minObs=Infinity;
 for(const q of [5,7,11,13]){
  const {abs,lines,v}=geometry(q,0);let seed=197;
  for(let r=2;r<=4;r++)for(let trial=0;trial<120;trial++){
   const ids=new Set();const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%v;};
   while(ids.size<r)ids.add(rand());
   const U=new Set([...ids].flatMap(i=>lines[i])), F=new Set(U);
   while(F.size<r*q+1)F.add(rand());
   if(trial%2){const a=[...F][rand()%F.size];F.delete(a);while(F.size<r*q+1)F.add(rand());perturbed++;}
   const exc=[...F].filter(x=>!U.has(x)).length+2*[...U].filter(x=>!F.has(x)).length;
   const viol=abs.filter(a=>!F.has(a)&&lines[a].filter(i=>F.has(i)).length>=r).length;
   need(viol>=q+1-r*(r+1)-exc,"odd conic perturbation");
   if(q+1-r*(r+1)-exc>0)need(viol>=1,"strict violation");
   odd++;minObs=Math.min(minObs,viol);
  }
 }
 return {evenCases:out.length,even:out,odd,perturbed,minObs};
}
const g=fieldControls();console.log(JSON.stringify({numeric:numeric(),field:{...g,even:g.even.filter(x=>x.q===32&&x.s===7)}}));
