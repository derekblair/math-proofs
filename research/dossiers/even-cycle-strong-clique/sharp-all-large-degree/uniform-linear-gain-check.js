"use strict";
const assert=require("node:assert/strict");
let arith=0,cycles=0,alternations=0,seed=792817465;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
for(let K=512;K<=23000;K+=3){
 const n=2*K+1,z=K>>8,l0=Math.ceil(K/64);
 assert(l0*(l0-1)/2-6>=l0*z);
 for(let l=2;l<l0;l++){
  const q=n-l,c=17*l,b=q-c,D=(q/5)|0,m0=Math.ceil((l+1)/3),s=l>>1;
  assert(q>127*l);assert(q-11*l-1>=4*D);assert(q-5*l-1>=z);
  assert(b>=4*c+4*m0+s+10);assert(q/2-c>=2*m0);
  assert(b>=2*c+2*m0+3);
  assert((l-(l/3|0))*Math.ceil(q/2)>=l*z);
  arith++;
 }
}
for(let l=2;l<=29;l++)for(let t=0;t<=l/2;t++)for(let rep=0;rep<8;rep++){
 const c=Math.max(t,Math.floor(l/2)+rep),m0=Math.ceil((l+1)/3),m=Math.ceil((l+1-2*t)/3),j=3*m-l-1+2*t;
 const b=4*c+4*m0+(l>>1)+11+(l+c+(l>>1))%2,q=b+c; // q+l odd
 assert.equal((q+l)%2,1);
 const T=2*c+2*m0+5, forcesRed=Array.from({length:c},(_,i)=>i<t?T-1:T);
 function shuffled(){
  const a=Array.from({length:b},(_,i)=>i);
  for(let i=b-1;i>0;i--){const j=rand(i+1);[a[i],a[j]]=[a[j],a[i]]}
  return a;
 }
 const neighbors=forcesRed.map(s=>new Set(shuffled().slice(0,s)));
 const contacts=Array.from({length:m},()=>new Set(shuffled().slice(0,Math.floor(q/2)+1-c)));
 const used=new Set(),word=[],bridge=new Map();
 function pick(S,light=true){const a=Array.from({length:b},(_,x)=>x).find(x=>!used.has(x)&&S.has(x)===light);assert.notEqual(a,undefined);used.add(a);return a;}
 for(let i=0;i<m;i++){
  const a=pick(contacts[i]),d=pick(contacts[i]);word.push(a,d);bridge.set(a,[d,i]);
 }
 for(let i=0;i<c;i++)word.push(pick(neighbors[i],i>=t),b+i,pick(neighbors[i],i>=t));
 word.push(...Array.from({length:b},(_,x)=>x).filter(x=>!used.has(x)).slice(j));
 assert.equal(word.length,q-j);
 const expanded=[];let doubles=0;
 for(let i=0;i<word.length;i++){
  const a=word[i],d=word[(i+1)%word.length],low=Math.min(a,d),high=Math.max(a,d);expanded.push(a);
  const br=bridge.get(a);
  if(br?.[0]===d)expanded.push(q+a,2*q+br[1],q+d);
  else if(high>=b&&!neighbors[high-b].has(low))expanded.push(3*q+doubles++);
 }
 assert.equal(doubles,2*t);assert.equal(expanded.length,q+l+1);
 assert.equal(new Set(expanded).size,expanded.length);cycles++;
}
for(let s=1;s<=50;s++){
 const m0=Math.ceil((2*s+1)/3),c=s+1,T=2*c+2*m0+5,b=4*c+4*m0+s+10;
 const red=Array.from({length:s+1},()=>new Set(Array.from({length:T-1},(_,i)=>i)));
 const used=new Set();
 for(let i=0;i<=s+1;i++){
  const a=Array.from({length:b},(_,j)=>j).find(x=>!used.has(x)&&!red[Math.max(0,i-1)].has(x)&&!red[Math.min(s,i)].has(x));
  assert.notEqual(a,undefined);used.add(a);
 }
 assert.equal(used.size,s+2);alternations++;
}
console.log({arith,cycles,alternations});
