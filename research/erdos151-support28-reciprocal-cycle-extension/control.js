'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs');
function pop(x){let n=0;for(;x;x&=x-1)n++;return n;}
const list=x=>Array.from({length:10},(_,i)=>i).filter(i=>x>>i&1);
function cycle(A){
 assert(A.length>=3&&A.every(a=>pop(a)===2));
 let seen=1, cnt;
 do{cnt=seen;for (let i=0;i<A.length;i++)if(seen>>i&1)seen|=A[i];}while(seen!==cnt);
 assert.equal(pop(seen),A.length);
}
const R=JSON.parse(fs.readFileSync(process.argv[2]));
const P=R.types.filter(t=>t.maxThreshold==='inf'||t.maxThreshold>2).map(t=>t.adj).filter(A=>
 !A.some((a,i)=>pop(a)===4&&A.some((b,j)=>i<j&&pop(b)===4&&pop(a&b)>=3)));
assert.equal(P.length,335);
const H5=P.filter(A=>A.filter(a=>pop(a)===4).length===5);
assert.equal(Math.max(...P.map(A=>A.filter(a=>pop(a)===4).length)),5);
assert.equal(H5.length,3);
for(const A of H5){
 const H=A.map((a,i)=>pop(a)===4?i:-1).filter(i=>i!==-1),T=A.map((a,i)=>pop(a)!==4?i:-1).filter(i=>i!==-1);
 const mask=H.reduce((r,i)=>r|1<<i,0);
 cycle(H.map(i=>H.reduce((r,j,k)=>r|((A[i]>>j&1)<<k),0)));
 assert(T.every(i=>pop(A[i]&mask)===2));
 const pairs=H.map(i=>T.map((j,k)=>A[i]>>j&1?k:-1).filter(i=>i>=0));
 const Q=Array(5).fill(0);
 for(const [i,j] of pairs){Q[i]|=1<<j;Q[j]|=1<<i;}
 cycle(Q);
}
let controls=0;
for(let mask=0;mask<1024;mask++){
 const left=i=>mask>>(i%5)&1,right=i=>mask>>(5+i%5)&1;
 const at=Array.from({length:5},(_,j)=>j).find(j=>left(j)===left(j+1));
 assert.notEqual(at,undefined);
 const parent=[], L=[],R=[];
 for(let k=0;k<5;k++){
  const i=(at+k)%5,c=left(at);
  parent[i]=k===0?[1-c,1-c]:[k%2,1-k%2];
  L[i]=k===0?1-c:1-parent[i][0];R[i]=k===0?c:1-parent[i][1];
  for(const j of [i,(i+1)%5]){
   assert(!(L[i]===left(j)&&L[i]===parent[i][0]));
   assert(!(R[i]===right(j)&&R[i]===parent[i][1]));
  }
  assert.notEqual(L[i],R[i]);
 }
 for(let i=0;i<5;i++){
  const j=(i+1)%5, bad=new Set();
  for(let p=0;p<2;p++)if(parent[i][p]===parent[j][p])bad.add(parent[i][p]);
  assert(bad.size<2);
 }
 controls++;
}
console.log('protected atlas',P.length,'five-high charts',H5.length,'boundary colorings',controls);
