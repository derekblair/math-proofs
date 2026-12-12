'use strict';
const assert=require('node:assert/strict');
const edges=Array.from({length:9},(_,i)=>[Math.floor(i/3),3+i%3]);
const bit=(x,i)=>x>>>i&1;
const parity=(x,row)=>{let p=0;for(let v=x&row;v;v&=v-1)p^=1;return p;};
let tests=0,connected=0,separated=0,fibers=0;
for(let e=0;e<512;e++)for(let k=0;k<64;k++){
 const rs=edges.filter((_,i)=>bit(e,i)).map(([a,b])=>(1<<a)|(1<<b));
 for(let v=0;v<6;v++)if(bit(k,v))rs.push(1<<v);
 const parents=Array.from({length:7},(_,i)=>i),find=i=>parents[i]===i?i:find(parents[i]);
 const union=(a,b)=>parents[find(a)]=find(b);
 edges.forEach(([a,b],i)=>{if(bit(e,i))union(a,b);});
 for(let v=0;v<6;v++)if(bit(k,v))union(v,6);
 const basis=Array(6).fill(0);
 for(let v of rs)for(let i=5;i>=0;i--)if(bit(v,i)){
  if(basis[i])v^=basis[i];else{basis[i]=v;break;}
 }
 const groups=new Map();
 for(let x=0;x<64;x++){
  const tr=rs.reduce((m,r,i)=>m|parity(x,r)<<i,0);
  const t=groups.get(tr)??[0,Array(9).fill(0)];groups.set(tr,t);
  t[0]++;
  edges.forEach(([a,b],i)=>t[1][i]+=bit(x,a)^bit(x,b));
 }
 for(let i=0;i<9;i++){
  const [a,b]=edges[i];let z=(1<<a)|(1<<b);
  for(let j=5;j>=0;j--)if(bit(z,j)&&basis[j])z^=basis[j];
  const same=find(a)===find(b);assert.equal(z===0,same);
  for(const [n,ones] of groups.values()){
   assert(same?(ones[i]===0||ones[i]===n):2*ones[i]===n);
   fibers++;
  }
  tests++;if(same)connected++;else separated++;
 }
}
assert.deepEqual([tests,connected,separated],[294912,249291,45621]);
console.log(JSON.stringify({tests,connected,separated,fiberChecks:fibers}));
