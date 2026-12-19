'use strict';
const assert=require('node:assert/strict');
const W=Array.from({length:8},(_,i)=>[1,4,7].reduce((s,d)=>s|1<<((i+d)%8),0));
const V=m=>Array.from({length:8},(_,i)=>i).filter(i=>m>>i&1);
const induced=(m)=>V(m).map(i=>V(W[i]&m).length);
const e=m=>induced(m).reduce((a,b)=>a+b,0)/2;
assert(W.every(a=>V(a).length===3));
for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)if(!(W[a]>>b&1)){
 const c=V(W[a]&W[b]).length;assert(c>=1&&c<=2);
}
for(let a=0;a<8;a++){
 const m=255^(W[a]|1<<a);assert.deepEqual(induced(m).sort(),[1,1,2,2]);
}
console.log('Wagner nonadjacent overlap 1–2; four nonneighbors induce P4');
const survivors=Array(9).fill(0),max=Array(9).fill(0);
for(let m=0;m<256;m++){
 const d=induced(m),t=d.length,E=e(m);max[t]=Math.max(max[t],E);
 if(t>0&&t<=6&&d.every(x=>x>=1&&x<=2)&&2*E>=4+t)survivors[t]++;
}
assert.deepEqual(survivors,[0,0,0,0,4,8,0,0,0]);
assert.deepEqual(max.slice(0,7),[0,0,1,2,4,5,7]);
for(const t of [4,5]){
 const contacts=32-t;
 assert(contacts>2*7+12);
 assert(contacts>2*8+2*5);
 assert(4*(t-4)<t);
}
console.log('one pure: surviving Wagner X masks C4=4, C5=8; both fail shared socket budget');
const survivors0=[];
for(let n0=0;n0<=10;n0++)for(let n1=0;n0+n1<=10;n1++)for(let E=27;E<=30;E++){
 if(2*E>52+4*n0+n1||2*E>n1+6*(10-n0-n1))continue;
 survivors0.push([n0,n1,E]);
}
assert.deepEqual(survivors0,[[1,0,27]]);
console.log('zero pure: only e>26 arithmetic case [n0,n1,e]=[1,0,27]; impossible via K333 link');
