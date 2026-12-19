'use strict';
const assert=require('node:assert/strict');
const W=Array.from({length:8},(_,i)=>[1,4,7].reduce((s,d)=>s|1<<((i+d)%8),0));
const V=m=>Array.from({length:8},(_,i)=>i).filter(i=>m>>i&1);
const f=Array(9).fill(0);
for(let m=0;m<256;m++){const s=V(m),e=s.reduce((a,b)=>a+V(W[b]&m).length,0)/2;f[s.length]=Math.max(f[s.length],e);}
assert.deepEqual(f,[0,0,1,2,4,5,7,9,12]);
function invisible(u){
 let ans=0;
 for(let k=0;k<=u;k++)for(let h=0;h<=9;h++)for(let p=0;p<=6;p++){
  if(2*h>k||4*p>2*u-k||2*h+4*p-h*p-p*(p-1)/2>u)continue;
  ans=Math.max(ans,h+p);
 }return ans;
}
const all=Array.from({length:8},()=>[]);
function rec(A,lo,s,t){
 if(A.length<10){for(let d=lo;d<=6;d++)rec([...A,d],d,s+d,t+f[d]);return;}
 if(s%2)return;
 const E=s/2,u=E-19;
 if(u<0||u>7||t<30+5*u-invisible(u))return;
 const B=[...A].reverse(),sum=(a)=>a.reduce((x,y)=>x+y,0);
 for(let j=1;j<=10;j++){
  if(E-sum(A.slice(0,10-j))>Math.floor(j*j/3))return;
  if(sum(B.slice(0,j))>j*(j-1)+sum(B.slice(j).map(d=>Math.min(d,j))))return;
 }
 all[u].push(A);
}
rec([],0,0,0);
assert.deepEqual(Array.from({length:8},(_,u)=>invisible(u)),[0,0,1,1,2,2,3,5]);
assert.deepEqual(all[5],[[0,4,4,4,6,6,6,6,6,6],[0,4,4,5,5,6,6,6,6,6]]);
assert.deepEqual(all.slice(6),[[],[]]);
console.log('u=0..7 degree profiles',all.map(a=>a.length).join(','));
console.log('u=5 remaining degree lists',JSON.stringify(all[5]));
console.log(JSON.stringify(all[1]));
