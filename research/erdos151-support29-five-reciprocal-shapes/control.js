'use strict';
const assert=require('node:assert/strict');
const f8=[[80,96,192,192,129,130,15,60],[112,96,192,192,129,131,15,60],[112,112,192,192,131,131,15,60],[48,144,96,192,67,133,28,42],[40,80,224,193,130,5,14,28],[168,112,224,65,130,7,14,21],[56,112,224,193,131,7,14,28]];
const f9=[[112,224,448,384,385,259,7,30,60],[112,416,192,192,385,3,269,30,82],[112,224,448,320,385,259,15,22,60],[112,224,448,448,385,259,15,30,60]];
const f10=[[208,672,448,896,769,258,517,15,60,90],[336,224,448,896,641,770,519,30,45,120],[240,240,960,960,771,771,15,15,60,60],[240,480,960,896,769,515,7,15,30,60],[720,480,832,896,257,514,7,11,30,45],[208,480,320,896,769,514,519,11,30,120],[336,224,384,960,641,770,11,30,45,56],[368,224,416,960,641,519,11,30,13,56],[208,480,960,640,769,514,7,15,22,60],[208,224,448,896,769,770,519,15,60,120],[80,224,448,768,897,770,519,22,60,120],[80,224,448,832,897,770,15,22,60,56],[112,224,480,832,897,519,15,22,28,56],[96,240,480,832,770,519,15,6,28,56],[720,480,448,640,257,514,7,15,534,297],[592,224,448,768,385,770,7,534,60,169],[624,224,480,832,385,7,15,534,28,137],[616,240,480,385,770,7,7,526,28,145],[616,480,832,385,768,3,7,522,30,149]];
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
const range=n=>Array.from({length:n},(_,i)=>i);
const bits=(m,n=10)=>range(n).filter(i=>m>>i&1);
const bit=(m,i)=>(m>>i)&1;
const on=(W,i,j)=>bit(W[i],j);
const mask=L=>L.reduce((m,i)=>m|1<<i,0);
const high=W=>mask(range(W.length).filter(i=>pop(W[i])===4));
const low=W=>mask(range(W.length).filter(i=>pop(W[i])===2));
for(const W of [...f8,...f9,...f10]){
 assert(W.every((r,i)=>!bit(r,i)&&pop(r)>=2&&pop(r)<=4&&range(W.length).every(j=>on(W,i,j)===on(W,j,i))));
 assert(W.every((r,i)=>bits(r,W.length).every(j=>!(r&W[j])))); // each link triangle-free
}
for(const W of f8){
 const H=high(W),ls=low(W);
 if(H){
  const [a,b]=bits(H,8);assert.equal(pop(H),2);assert(!on(W,a,b));
  const X=W[a]&W[b];assert.equal(pop(X),2);assert.equal(X&ls,X);
  for(const i of bits(255&~(H|X),8))assert.equal(pop(W[i]&H),1);
 }
 for(const i of bits(ls,8)){
  assert(pop(W[i]&ls)<=1);
  for(const j of bits(ls,8))if(i<j&&W[i]===W[j])assert.equal(W[i],H);
 }
}
for(const k of [2,3]){
  const counts=[];
  for (const W of f10) {
    let count=0;
    for (const u of bits(high(W))) for (const v of bits(W[u]&high(W))) {
      if (k===2) {
        if(u>=v)continue;
        const P=(1<<u)|(1<<v);
        for(const x of bits(W[u]&~P&1023))for(const y of bits(W[v]&~P&1023))
          if(x!==y&&(W[x]&P)===(1<<u)&&(W[y]&P)===(1<<v)&&!on(W,x,y))count++;
      } else for(const w of bits(W[v]&high(W))) {
        if(u>=w||on(W,u,w))continue;
        const P=(1<<u)|(1<<v)|(1<<w);
        for(const x of bits(W[u]&~P&1023))for(const y of bits(W[w]&~P&1023))
          if(x!==y&&(W[x]&P)===(1<<u)&&(W[y]&P)===(1<<w))count++;
      }
    }
    counts.push(count);
  }
  console.log('induced high P'+k,counts.reduce((x,y)=>x+y,0),JSON.stringify(counts));
}
const retained=[];
for(let p=0;p<=10;p++)for(let d=0;d<=2;d++){
  if(d&&p<d+1)continue;
  if(3*p-2*d>(d?6:8))continue;
  retained.push([p,d]);
}
assert.deepEqual(retained,[[0,0],[1,0],[2,0],[2,1],[3,2]]);
console.log('shape pairs [p,d]',JSON.stringify(retained));
