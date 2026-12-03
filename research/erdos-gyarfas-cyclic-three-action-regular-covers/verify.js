"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const A=JSON.parse(fs.readFileSync(process.argv[2]??"words.json","utf8"));
const E={"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]],"tetra":[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]]};

const mod=(x,n)=>(x%n+n)%n;
function phases(case0){
 const {name,t,swap,W}=case0;
 const power=([x,y],s)=>s===0?[x,y]:s===1?[-y,x-y]:[y-x,-x];
 const inv=([x,y,s])=>[...power([-x,-y],mod(-s,3)),mod(-s,3)];
 const U=[0,0,1],V=[1,0,t],g=swap?[U,V]:[V,U];
 // edges indexed 1,2; the inverse walked gain is stored.
 const u=swap?V:U,v=swap?U:V,labels=[null,u,v],O=[];
 let x=0,y=0,z=0;
 for(let i=0;i<W.length;i++){
  const b=W[i],c=W[(i+1)%W.length],edge=E[name].find(([u,v])=>b===u&&c===v||b===v&&c===u);if(!edge)throw Error("edge");
  O.push([b,x,y,z]);if(!edge[2])continue;
  let g=labels[edge[2]];
  if(b===edge[0])g=inv(g); // inverse of the forward voltage
  const [a,b0,s]=g,[X,Y]=power([x,y],s);x=a+X;y=b0+Y;z=mod(s+z,3);
 }
 if(x||y||z)throw Error("closure");
 return O;
}
function primeNorms(P){
 let max=0;const bad=new Set();
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)if(P[i][0]===P[j][0]&&P[i][3]===P[j][3]){
  const a=P[i][1]-P[j][1],b=P[i][2]-P[j][2];let d=a*a-a*b+b*b;if(!d)throw Error("collision");
  max=Math.max(d,max);for(let p=2;p<=d;p++)if(d%p===0){bad.add(p);while(d%p===0)d/=p;}
 }
 return {max,bad:[...bad].sort((a,b)=>a-b)};
}
const have=new Set();let count=0,largestNorm=0;const lengths={},bad=new Set();
for(const w of A){
 const tag=[w.name,w.t,w.swap,w.exact].join();assert(!have.has(tag));have.add(tag);
 assert([16,32,64].includes(w.W.length));const O=phases(w),d=primeNorms(O);
 largestNorm=Math.max(largestNorm,d.max);for(const p of d.bad){assert(p===2||p===3);bad.add(p);}
 count+=O.length;lengths[O.length]=(lengths[O.length]??0)+1;
 // Formal group-ring coefficient vectors, keeping both raw translations.
 const R=[null,w.swap?w.t:1,w.swap?1:w.t], C=[[0,0,0],[0,0,0]];
 let j=0;
 for(let i=0;i<w.W.length;i++){
  const a=w.W[i],b=w.W[(i+1)%w.W.length],e=E[w.name].find(([x,y])=>a===x&&b===y||b===x&&a===y);
  assert(e);if(!e[2])continue;const z=e[2],k=R[z];
  if(e[0]===a){C[z-1][j]++;j=mod(j+k,3);}
  else {j=mod(j-k,3);C[z-1][j]--;}
 }
 assert.equal(j,0);
 for(const row of C){assert(row.every(x=>x===row[0]));if(w.exact)assert(row.every(x=>x===0));}
}
const want=[];for(const n of Object.keys(E))for(const t of [0,1,2])for(const swap of [false,true]){
 want.push([n,t,swap,false].join());if(n==="tetra")want.push([n,t,swap,true].join());
}
assert.deepEqual([...have].sort(),want.sort());
console.log(JSON.stringify({cases:have.size,phases:count,largestNorm,exceptionalNormPrimes:[...bad].sort(),lengths}));
