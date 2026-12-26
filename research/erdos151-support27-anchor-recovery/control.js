'use strict';
const assert=require('node:assert/strict');
const pop=x=>{let a=0;for(;x;x&=x-1)a++;return a};
const pairs=[];
for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)pairs.push([a,b]);
// Literal check of dense small triangle-free links.
const hist={11:0,12:0};
for(let m=0;m<1<<pairs.length;m++){
 const n=pop(m);if(n!==11&&n!==12)continue;
 const A=Array(7).fill(0);
 for(let i=0;i<pairs.length;i++)if(m>>i&1){const [u,v]=pairs[i];A[u]|=1<<v;A[v]|=1<<u;}
 if(pairs.some(([u,v])=>(A[u]>>v&1)&&(A[u]&A[v])))continue;
 const B=A.map(()=>-1);
 for(let i=0;i<7;i++)if(B[i]<0){
  B[i]=0;const Q=[i];
  for(let j=0;j<Q.length;j++)for(let v=0;v<7;v++)if(A[Q[j]]>>v&1){
   if(B[v]<0){B[v]=1-B[Q[j]];Q.push(v);}
   else assert.notEqual(B[v],B[Q[j]]);
  }
 }
 assert.equal(Math.min(B.filter(x=>x===1).length,B.filter(x=>x===0).length),3);
 hist[n]++;
}
assert.deepEqual(hist,{11:420,12:35});
console.log('all labeled dense triangle-free seven-slot links',hist);
const E=[];
for(let u=0;u<3;u++)for(let v=3;v<7;v++)if(u!==0||v!==3)E.push([u,v]);
E.push([0,7],[3,7]);
let checked=0;
for(let mask=0;mask<1<<E.length;mask++){
 const works=colors=>E.every(([u,v],i)=>
    ((colors>>u)&1)!==((colors>>v)&1)||((colors>>u)&1)!==((mask>>i)&1));
 const brute=Array.from({length:256},(_,i)=>i).some(works);
 const short=[7,120,135,248].some(works); // complement on base 7 slots, either color on w
 assert(brute&&short);
 checked++;
}
assert.equal(checked,8192);
console.log('mixed-wing precolorings extended',checked);
for(const A of [0,2]){
 let least=Infinity;
 for(const b of [0,1])for(let p=b;p<=7+b;p++){
  const k=27-p,j=b?9-p:0;
  const M=b?(p-1+Math.floor((p-1)**2/4)):Math.floor(p*p/4);
  const m=b&&p===8?(A===0?17:18):M;
  const H=Math.max(0,2*j,8*p-k+A-2*m);
  const margin=27*k+9*H+3*j-32*Math.floor((1188-7*k-H)/2)+16092;
  assert(margin>0);least=Math.min(least,margin);
 }
 assert.equal(least,3);
 console.log('all R54 scalar rows at A=',A,'minimum strict margin',least);
}
