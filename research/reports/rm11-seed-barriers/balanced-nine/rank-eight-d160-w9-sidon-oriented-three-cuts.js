#!/usr/bin/env node
"use strict";
const fs=require('node:fs');
const A=[0,1,2,4,8,16,32,64,57,86,115,124];
const cut=[], rhs=[], eligible=[];
const pc=x=>{let c=0;for(;x;x&=x-1)c++;return c;};
for(let d=0;d<128;d++){
 const n=A.filter(x=>pc(d&x)%2).length;
 if(n===3||n===9){cut.push(d);rhs.push(+(n===3));}
 if(A.reduce((s,x,i)=>s+(i<10?1:-1)*(1-2*(pc(d&x)%2)),0)%3)eligible.push(d);
}
const bases=[];
function make(B,mask,start){
 if(B.length===5){
  const inv=new Uint8Array(32);
  for(let s=1;s<32;s++){
   let z=0;for(let j=0;j<5;j++)if(s>>j&1)z^=B[j];
   inv[z]=s;
  }
  const t=inv.indexOf(31);
  bases.push([B,t,inv]);return;
 }
 for(let x=start;x<32;x++)if(!(mask>>>x&1)){
  let m=mask;for(let j=0;j<32;j++)if(mask>>>j&1)m|=1<<(j^x);
  make([...B,x],m,x+1);
 }
}
make([],1,1);
if(bases.length!==83328||cut.length!==16)throw Error('fixed chart');
const weights=Array.from({length:32},(_,i)=>pc(i));
const bySupport=new Uint8Array(128);
const all=new Uint16Array(9);
// Reference all 256 choices of lifts with odd plane parity.
for(let lifts=0;lifts<512;lifts++)if(pc(lifts&15)%2){
 for(let i=0;i<9;i++)all[i]=(i<4?i:1<<(i-2))|((lifts>>i&1)<<7);
 bySupport.fill(0);
 for(let s=1;s<512;s++)if(pc(s)===2||pc(s)===4){
  let z=0;for(let i=0;i<9;i++)if(s>>i&1)z^=all[i];
  bySupport[z&127]|=1<<(z>>7);
 }
 const cnt=[0,0,0];
 for(let d=1;d<128;d++){
  const m=weights[d>>2],w=d&3;
  const row=m===2&&w===0?(d>>2)<<4:m===3?((d>>2)<<4)|(1<<w):m===4&&w===0?(d>>2)<<4:0;
  const expected=row?1<<(pc(row&lifts)%2):m===5||m===4&&w!==0?0:3;
  if(bySupport[d]!==expected)throw Error('lift support');
  cnt[pc(expected)]++;
 }
 if(cnt.join(',')!=='19,55,53')throw Error('histogram');
}
const Xs=fs.readFileSync(process.argv[2],'utf8').trim().split(/\n/).map(r=>r.match(/^\d+(?: \d+){3}/)?.[0].split(' ').map(Number)).filter(Boolean);
const equations=new Uint16Array(9),parity=new Uint8Array(9),ofs=new Uint8Array(32),opts=new Uint8Array(5);
let total=0,pass=0;
const survivors=[];
for(const X of Xs){
 if(X.length!==4||(X[0]^X[1]^X[2]^X[3]))throw Error('plane');
 const mp=new Map([[0,0]]);
 for(const v of [X[1]^X[0],X[2]^X[0],1,2,4,8,16,32,64])if(!mp.has(v)){
  const m=mp.size;for(const [z,k] of [...mp])mp.set(z^v,k|m);
 }
 const cuts=cut.map(d=>mp.get(d)),cnt=new Uint8Array(32),value=new Uint8Array(32),allow=new Uint8Array(32);
 for(const z of cuts){cnt[z>>2]++;value[z>>2]=z&3;}
 for(const x of eligible){const z=mp.get(x^X[0]);allow[z>>2]|=1<<(z&3);}
 let seen=0,yes=0;
 for(const [B,t,inv] of bases){
  if(cnt[t]||B.some(b=>cnt[t^b]>1||!allow[b]))continue;
  function dfs(i,acc,target){
   if(i===5){
    if(acc!==target)throw Error('offset');
    seen++;
    for(let j=1;j<32;j++){const bit=j&-j;if(j!==bit)ofs[j]=ofs[j^bit]^ofs[bit];}
    equations.fill(0);equations[3]=15;parity[3]=1;
    for(let j=0;j<cuts.length;j++){
     const s=inv[cuts[j]>>2],w=(cuts[j]&3)^ofs[s],n=weights[s];
     let row=n===2&&w===0?s<<4:n===3?(s<<4)|(1<<w):n===4&&w===0?s<<4:0;
     let r=rhs[j];
     while(row){
      const b=31-Math.clz32(row);
      if(!equations[b]){equations[b]=row;parity[b]=r;break;}
      row^=equations[b];r^=parity[b];
     }
     if(!row&&r)return;
    }
    yes++;
    const back=Array.from(mp.keys()).reduce((z,x)=>(z[mp.get(x)]=x,z),[]);
    const projected=[...X,...B.map((b,j)=>X[0]^back[(b<<2)|ofs[1<<j]])];
    const rows=Array.from(equations,(e,j)=>[e,parity[j]]).filter(([e])=>e);
    survivors.push({projected,rows});
    return;
   }
   const b=1<<i;
   for(let mask=opts[i];mask;mask&=mask-1){
    const z=31-Math.clz32(mask&-mask);
    if(i===4&&(acc^z)!==target)continue;
    ofs[b]=z;dfs(i+1,acc^z,target);
   }
  }
  for(let T=0;T<4;T++){
   let valid=true;
   for(let j=0;j<5;j++){
    const b=B[j],x=t^b;
    opts[j]=cnt[x]?allow[b]&(1<<(T^value[x])):allow[b];
    if(!opts[j]){valid=false;break;}
   }
   if(valid)dfs(0,0,T);
  }
 }
 total+=seen;pass+=yes;console.log(X.join(' '),seen,yes,seen-yes);
}
console.log('checked, orientation-consistent, rejected',total,pass,total-pass);
if(Xs.length===27&&(total!==9508003||pass!==97))throw Error('root census mismatch');

if(process.argv[3])fs.writeFileSync(process.argv[3],survivors.map(r=>JSON.stringify(r)).join("\n")+"\n");
