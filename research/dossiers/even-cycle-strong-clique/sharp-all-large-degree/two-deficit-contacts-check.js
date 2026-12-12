"use strict";
const assert=require("node:assert/strict");

let tested=0, total=0, bad=[];
function go(n,left,i,parts){
 if(left===0){
  const B=Array.from({length:n},()=>Array(n).fill(false));let v=0;
  const mark=[];
  for(const part of parts){
    const a=part===3?3:part<=2?part:part-1;
    if(part===3){for(let x=0;x<3;x++)for(let y=x+1;y<3;y++)B[v+x][v+y]=B[v+y][v+x]=true;}
    else for(let x=1;x<a;x++)B[v][v+x]=B[v+x][v]=true;
    if(a<=2||part===3)mark.push(v);else mark.push(v,v+1);
    v+=a;
  }
  let failures=[];
  for(const x of mark){
   const dp=new Int32Array((1<<n)*n).fill(0);
   dp[(1<<x)*n+x]=1;
   const accepted=Array(n).fill(false);
   for(let s=1<<x;s<1<<n;s++){
    if(!(s>>x&1))continue;
    for(let y=0;y<n;y++){
     const w=dp[s*n+y];if(!w)continue;
     if(w>>(n-1)&1)accepted[y]=true;
     for(let z=0;z<n;z++)if(!(s>>z&1))dp[(s|1<<z)*n+z]|=w<<(B[y][z]?2:1);
    }
   }
   for(let y=0;y<n;y++)if(y!==x){++tested;if(!accepted[y])failures.push([x,y]);}
  }
  if(failures.length)bad.push({n,parts,failures});
  ++total;
  return;
 }
 for(let j=i;j<=left+1;++j){
  const a=j<=3?j:j-1;
  if(a<=left)go(n,left-a,j,[...parts,j]);
 }
}
for(let n=5;n<=13;n+=2)go(n,n,1,[]);
assert.equal(bad.length,1);
assert.deepEqual([bad[0].n,bad[0].parts],[5,[2,3]]);
console.log(JSON.stringify({total,tested,count:bad.length,bad:bad.slice(0,30)}));
