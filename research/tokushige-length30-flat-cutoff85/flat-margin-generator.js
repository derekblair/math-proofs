"use strict";
const fs=require("fs");
const P=JSON.parse(fs.readFileSync("profiles10.json","utf8"));
if(P.length!==42382) throw Error("exact length-10 atlas");
const D=Array.from({length:27},(_,x)=>[x%3,(x/3|0)%3,(x/9|0)%3]);
const B=[[0,1],[0,2],[1,2]];
function enc(h,i){return h.slice(i,i+3).reduce((k,a,j)=>k|a[0]<<(8*j)|a[1]<<(8*j+4),0)}
function shiftRoot(h,z){return h.map((a,j)=>a.map((_,v)=>a[(v-z[j]+3)%3]));}
// Verify the two flat constraints are equivalent to the cyclic table.
const H=[];for(let a=0;a<=10;a++)for(let b=0;b+a<=10;b++)H.push([a,b,10-a-b]);
let nt=0;for(const a of H)for(const b of H){
 const c=a.map((v,i)=>10-v-b[i]);
 if(c.some(v=>v<0)||a.some((v,i)=>v+b[(i+1)%3]+c[(i+2)%3]!==10))continue;
 if(a.some((_,i)=>b[i]!==a[(i+1)%3]||c[i]!==a[(i+2)%3]))throw Error("flat rotation");
 nt++;
}
if(nt!==66)throw Error("flat table count");
const index=new Map(), first=new Map();
const candidateData=[], profileData=Buffer.alloc(10*P.length);
const weights=P.map(([S,W],i)=>{
 let h=Array.from({length:6},()=>[0,0,0]);
 for(let k=0;k<S.length;k++){
  const t=D[S[k]];
  for(let j=0;j<3;j++){h[j][t[j]]+=W[k];let [a,b]=B[j];h[3+j][(3+t[b]-t[a])%3]+=W[k];}
 }
 let at=10*i;for(let k=0;k<S.length;k++)for(let c=0;c<W[k];c++)profileData[at++]=S[k];if(at!==10*(i+1))throw Error("profile length");
 const r=enc(h,0),t=enc(h,3);
 if(!first.has(r))first.set(r,new Map());const F=first.get(r);
 if(!F.has(t))F.set(t,[]);F.get(t).push(i);
 for(let j=0;j<27;j++){
  let z=D[j],rk=enc(shiftRoot(h.slice(0,3),z),0),tk=enc(shiftRoot(h.slice(3),B.map(([a,b])=>(3+z[b]-z[a])%3)),0);
  if(!index.has(rk))index.set(rk,new Map());const V=index.get(rk);
  if(!V.has(tk))V.set(tk,[]);V.get(tk).push(27*i+j);
 }
 return [r,t];
});
// Once all h_{C-A} and h_{C-B} are flat, h_1(v)=h_0(v+1),
// h_2(v)=h_0(v+2). Undo these shifts to use the same exact root group.
function want(a,b){
 let r=0;
 for(let i=0;i<24;i+=8){
  let x=(a>>i&15)+(b>>i&15),y=(a>>(i+4)&15)+(b>>(i+4)&15);
  if(x>10||y>10||x+y<10)return -1;
  r|=(10-x)<<i|(10-y)<<(i+4);
 }
 return r;
}
let probes=0,pairs=0,found=0,compressed=0,biggest=0,peak=[];
for(const [root,F] of first){
 const V=index.get(root);
 for(const [a,I] of F){
  probes+=V.size;
  for(const [b,J] of V){
   const c=want(a,b);
   if(c<0)continue;
   pairs++;
   const L=V.get(c);
   if(L){for(const id of I)for(const jd of J)for(const kd of L)candidateData.push(27*id,jd,kd);compressed++;const x=I.length*J.length*L.length;found+=x;biggest=Math.max(x,biggest);if(peak.length<10)peak.push({root,a,b,c,n:x});}
  }
 }
}
if(candidateData.length!==3*found||found!==925782||compressed!==316955)throw Error("candidate roster");
const packed=Buffer.alloc(4*candidateData.length);for(const [i,v] of candidateData.entries())packed.writeUInt32LE(v,4*i);
fs.writeFileSync("CANDIDATES.bin",packed);fs.writeFileSync("PROFILES.bin",profileData);
console.log(JSON.stringify({profiles:P.length,firstGroups:first.size,indexGroups:index.size,probes,pairs,compressed,found,biggest,peak}));
