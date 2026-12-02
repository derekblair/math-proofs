'use strict';
const assert=require('node:assert/strict');
const inc=[[0,1],[0,2],[0,3],[1,2],[1,3],[1,4],[2,3],[2,4],[2,5],[3,4],[3,5],[4,5]];
const hidden=inc.filter(([u,v])=>v-u>=2);
const V={0:6,1:1,3:1,5:14,54:1,62:38,64:1,65:1,80:14,96:1};
const p=[0,0,0,0,1,3],P=[0,1,2,3,4,5];
let U=0,N=0,S=0,quadratic=0;
const C=Array(inc.length).fill(0),A=Array(hidden.length).fill(0),B=Array(hidden.length).fill(0),SU=Array(hidden.length).fill(0),histo=new Map();
function rec(i){
 if(i===P.length){
  const r=Array(6);P.forEach((x,j)=>r[x]=j);
  if(p.some((s,x)=>r.some((v,y)=>(s>>y&1)&&v>r[x])))return;
  U++;
  let h=0;
  hidden.forEach(([a,b],j)=>{if(r[a]>r[b])h|=1<<j;});
  const v=V[h]||0,w=1+16*v;
  N+=w;S+=v;histo.set(h,(histo.get(h)||0)+1);
  inc.forEach(([a,b],j)=>C[j]+=w*Number(r[a]>r[b]));
  hidden.forEach(([a,b],j)=>{
   if(Math.abs(r[a]-r[b])===1){quadratic+=w*(Number(((h^(1<<j))&3)===3)-Number((h&3)===3));if(r[a]<r[b])A[j]+=w;else B[j]+=w;SU[j]+=v*(r[a]<r[b]?1:-1);}
  });
  return;
 }
 for(let j=i;j<P.length;j++){[P[i],P[j]]=[P[j],P[i]];rec(i+1);[P[i],P[j]]=[P[j],P[i]];}
}
rec(0);
assert(U===150&&histo.size===41&&S===215&&N===3590);
assert(C.join(',')==='1180,874,810,1062,1174,638,1195,1174,810,1062,874,1180');
assert(C.every(v=>3*v<N)&&A.every((x,i)=>x===B[i])&&SU.every(x=>!x));
assert(quadratic===416);
console.log({quadratic,U,histories:histo.size,S,N,C,A,B,hidden});
