'use strict';
const fs=require('fs'),crypto=require('crypto');
const N=20,rooted=[[],[[]]];
for(let n=2;n<=N/2;n++){
 const pool=rooted.flatMap((z,b)=>z.map(t=>[b,t]));const P=[];
 function parts(r,j,z){if(!r){P.push(z);return;}
  for(let i=j;i<pool.length;i++){const [b,w]=pool[i];if(b>r)break;parts(r-b,i,z.concat([w]));}
 }
 parts(n-1,0,[]);rooted[n]=P;
}
const counts=Array.from({length:N},()=>[0,0,0,0]);
const f=Object.fromEntries(Array.from({length:9},(_,i)=>i+9).map(k=>[k,fs.openSync('SK'+k+'.txt','w')]));
function consider(T){
 const G=[],E=[];
 function walk(t,p){
  const u=G.length;G.push([]);
  if(p>=0){E.push(p,u);G[p].push(u);G[u].push(p);}
  for(const w of t)walk(w,u);
 }
 walk(T,-1);
 const L=G.filter(d=>d.length===1).length,H=N-L;
 let masks=H<2?N:1<<(H-2);
 if(H>=2)for(let u=0;u<N;u++)if(G[u].length>1)masks*=1+G[u].filter(v=>G[v].length===1).length;
 counts[L][0]++;counts[L][1]+=masks;
 if(!f[L])return;
 const row=E.join(' ');
 fs.writeSync(f[L],row+'\n');counts[L][2]++;counts[L][3]+=masks;
}
const pool=rooted.slice(0,N/2).flatMap((xs,b)=>xs.map(t=>[b,t]));
function parts(r,j,z){
 if(!r){consider(z);return;}
 for(let i=j;i<pool.length;i++){const [b,w]=pool[i];if(b>r)break;parts(r-b,i,z.concat([w]));}
}
parts(N-1,0,[]);
const H=rooted[N/2];
for(let i=0;i<H.length;i++)for(let j=i;j<H.length;j++)consider([...H[i],H[j]]);
for(const i of Object.keys(f))fs.closeSync(f[i]);
for(let l=2;l<N;l++)console.log(l,...counts[l]);
