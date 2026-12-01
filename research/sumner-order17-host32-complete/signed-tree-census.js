"use strict";
const fs=require('fs');
function mul(n,k){
 let z=1n;
 for(let i=1;i<=k;i++){z*=n+BigInt(i)-1n;if(z%BigInt(i))throw Error('noninteger binomial');z/=BigInt(i);}
 return z;
}
function code(A,v,p){
 const children=A[v].filter(w=>w!==p).map(w=>code(A,w,v)).sort((a,b)=>a.key.localeCompare(b.key));
 let ways=1n,fix=1n;
 for(let i=0;i<children.length;){
  let j=i+1;
  while(j<children.length&&children[i].key===children[j].key)j++;
  const k=j-i,w=children[i].ways;
  ways*=mul(2n*w,k);
  fix*=k%2?0n:mul(w,k/2);
  i=j;
 }
 return {key:'('+children.map(x=>x.key).join('')+')',ways,fix};
}
function center(A){
 const d=A.map(a=>a.length),q=A.flatMap((a,i)=>a.length===1?[i]:[]);
 let rem=A.length,i=0,j=q.length;
 while(rem>2){
  if(i===j)throw Error('disconnected');
  rem-=j-i;
  while(i<j){for(const w of A[q[i++]])if(--d[w]===1)q.push(w);}
  j=q.length;
 }
 const C=q.slice(i);if(C.length!==rem||C.length<1||C.length>2)throw Error('bad center');
 return C;
}
function count(A){
 const c=center(A);
 if(c.length===1)return code(A,c[0],-1);
 const [a,b]=c,x=code(A,a,b),y=code(A,b,a);
 if(x.key===y.key){
  if(A.length%2)throw Error('odd equal split');
  return {ways:x.ways*x.ways,fix:x.ways};
 }
 return {ways:2n*x.ways*y.ways,fix:0n};
}
let totals=[0n,0n,0n];
for(let l=2;l<=16;l++){
 const F=fs.readFileSync('SK'+l+'.txt','utf8').trim();
 let n=0,w=0n,f=0n;
 for(const s of F.split('\n')){
  const E=s.split(' ').map(Number);if(E.length!==32)throw Error('bad tree');
  const A=Array.from({length:17},()=>[]);
  for(let i=0;i<E.length;i+=2){const x=E[i],y=E[i+1];A[x].push(y);A[y].push(x);}
  if(A.filter(e=>e.length===1).length!==l)throw Error('leaf roster');
  const t=count(A);w+=t.ways;f+=t.fix;n++;
 }
 if((w+f)%2n)throw Error('Burnside parity');
 console.log(l,n,String(w),String(f),String((w+f)/2n));
 totals[0]+=BigInt(n);totals[1]+=w;totals[2]+=f;
}
if(totals[0]!==48629n)throw Error('skeleton completeness');
console.log('TOTAL',...totals.map(String),String((totals[1]+totals[2])/2n));

