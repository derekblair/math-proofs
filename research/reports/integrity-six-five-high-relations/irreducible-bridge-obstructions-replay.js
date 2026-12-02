'use strict';
const assert=require('node:assert/strict');
const n=9,p=[0,0,0,1,0,3,4,0,0].map((x,i)=>i>=2&&i<7?x<<2:x);
for(let a=0;a<2;a++)for(let b=2;b<9;b++)if(a!==1||b!==2)p[b]|=1<<a;
for(let a=2;a<7;a++)for(let b=7;b<9;b++)if(a!==5||b!==7)p[b]|=1<<a;
assert(p.every((s,i)=>p.every((t,j)=>!(s>>j&1)||!(t&~s))));
const c=Array.from({length:n},()=>Array(n).fill(0));let N=0;
function rec(s,a){
 if(a.length===n){N++;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)c[a[i]][a[j]]++;return;}
 for(let i=0;i<n;i++)if(!(s>>i&1)&&!(p[i]&~s))rec(s|1<<i,a.concat(i));
}rec(0,[]);
const B=[[0,2],[0,4],[1,2],[1,4],[2,3],[3,4]].map(([i,j])=>c[j+2][i+2]);
const bridges=[c[2][1],c[7][5]],caps=[c[0][1],c[7][8]];
assert(N===67&&B.join(',')==='22,6,46,21,6,45'&&bridges.join(',')==='15,15');
assert(B.concat(bridges).every(k=>3*Math.min(k,N-k)<N));
assert(caps.every(k=>3*Math.min(k,N-k)>=N));
const edges=B.length&&[[0,2],[0,4],[1,2],[1,4],[2,3],[3,4]];
for(let i=0;i<edges.length;i++){
 let s=1,t=0;while(t!==s){t=s;edges.forEach(([a,b],j)=>{if(j!==i&&s&((1<<a)|(1<<b)))s|=(1<<a)|(1<<b);});}
 assert(s===31);
}
console.log({p,N,B,bridges,caps});
for(let k=3;k<=4;k++){
 const n=5*k, q=[0,1,0,3,4],p=Array(n).fill(0);
 for(let i=0;i<n;i++){
  const block=Math.floor(i/5);
  p[i]=q[i%5]<<(5*block);
  for(let j=0;j<5*block;j++)if(!(i%5===0&&j===5*block-2))p[i]|=1<<j;
 }
 const c=Array.from({length:n},()=>Array(n).fill(0));let N=0;
 function rec(s,a){
  if(a.length===n){N++;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)c[a[i]][a[j]]++;return;}
  for(let i=0;i<n;i++)if(!(s>>i&1)&&!(p[i]&~s))rec(s|1<<i,a.concat(i));
 }rec(0,[]);
 const accepted=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(3*Math.min(c[i][j],c[j][i])>=N)accepted.push([i,j,c[i][j]]);
 assert(accepted.length>0&&accepted.every(([i,j])=>Math.floor(i/5)===Math.floor(j/5)&&(i<5||i>=n-5)));
 assert(accepted.some(([i])=>i>=n-5)&&accepted.some(([i])=>i<5));
 console.log({k,N,accepted});
}