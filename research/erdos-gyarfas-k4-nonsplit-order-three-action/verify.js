"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),E={"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]],"tetra":[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]]};
const {direct,doubles}=JSON.parse(fs.readFileSync(process.argv[2]??"words.json","utf8"));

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

function rawLetters(name,W){
 const R=[];for(let i=0;i<W.length;i++){
   const a=W[i],b=W[(i+1)%W.length],e=E[name].find(([u,v])=>a===u&&b===v||b===u&&a===v);if(e[2])R.push((a===e[0]?1:-1)*e[2]);}
 return R;
}
function grid3(R){
 let x=0,y=0;const B=new Map();
 for(const g of R){if(g===2){y++;continue;}if(g===-2){y--;continue;}
   if(g===-1)x--;const a=B.get(x)??new Map();a.set(y,(a.get(y)??0)+Math.sign(g));B.set(x,a);
   if(g===1)x++;
 }
 if(x||y)return null;const Z=Array(9).fill(0),m=x=>(x%3+3)%3;
 for(const [x,line]of B){
  const L=[...line.keys()].sort((a,b)=>a-b);let z=0;
  for(let y=L[0];y<=L.at(-1);y++){z+=line.get(y)??0;Z[m(x)+3*m(y)]+=z;}
  if(z!==0)throw Error("nonclosed winding");
 }
 return Z;
}


function graph(x,p=0,r=0){
 const {name,t,swap}=x,m=(a)=>p?mod(a,p):a;
 function power(a,b,j){
  if(r)return [m(a*(j===0?1:j===1?r:m(r*r))),0];
  return j===0?[a,b]:j===1?[-b,a-b]:[b-a,-a];
 }
 const embed=([a,b,j])=>r?[m(a+b*r),0,j]:[m(a),m(b),j];
 const mul=([a,b,j],[x,y,k])=>{const [c,d]=power(x,y,j);return embed([a+c,b+d,(j+k)%3]);};
 const inv=([a,b,j])=>{const k=mod(-j,3),[c,d]=power(-a,-b,k);return embed([c,d,k]);};
 const U=[0,0,1],V=[1,0,t],g1=swap?V:U,g2=swap?U:V;
 const G=[[0,0,0],g1,g2,inv(g1),inv(g2)],rows=E[name],A=Array.from({length:1+Math.max(...rows.flatMap(r=>r.slice(0,2)))},()=>[]);
 for(const [a,b,g]of rows){A[a].push([b,g]);A[b].push([a,g===0?0:g+2]);}
 function phase(W){
  const R=[];let q=[0,0,0];for(let i=0;i<W.length;i++){
   const a=W[i],b=W[(i+1)%W.length],e=A[a].find(e=>e[0]===b);if(!e)throw Error("bad edge");
   R.push([a,...q]);q=mul(q,G[e[1]]);
  }if(q.some(x=>x!==0))throw Error("open cycle");return R;
 }
 function step(x,e){return [e[0],...mul(x.slice(1),G[e[1]])];}
 function action(h,x){return [x[0],...mul(h,x.slice(1))];}
 const key=x=>x.join(",");
 return {p,A,phase,step,action,mul,inv,key};
}

const keys=new Set();let phasesChecked=0,largestNorm=0;
for(const x of direct){
 const k=[x.t,x.swap].join();assert(!keys.has(k));keys.add(k);assert.equal(x.name,"tetra");assert.equal(x.W.length,32);
 const P=phases(x),N=primeNorms(P);assert(N.bad.every(p=>p===2||p===3));largestNorm=Math.max(largestNorm,N.max);phasesChecked+=P.length;
 const c=grid3(rawLetters(x.name,x.W));assert(c);const out=[0,0,0];
 for(let y=0;y<3;y++)for(let z=0;z<3;z++){
  const e=x.swap?mod(x.t*z+y,3):mod(z+x.t*y,3);out[e]+=c[z+3*y];
 }
 assert.deepEqual(out,[0,0,0]);
}
assert.deepEqual([...keys].sort(),["0,false","0,true","1,false","1,true"]);
const two=new Set();
for(const a of doubles){
 const {word,start,end,bridge}=a;assert.equal(word.name,"tetra");assert.equal(word.t,2);
 assert(!two.has(word.swap));two.add(word.swap);
 const G=graph(word),C=G.phase(word.W),D=bridge.length-1;assert.equal(D,16);assert.equal(C.length,D);
 assert(C[start]&&C[end]);assert.equal(bridge[0],C[start][0]);assert.equal(bridge.at(-1),C[end][0]);
 const P=[C[start]];for(let i=1;i<bridge.length;i++){
  const v=bridge[i-1],w=bridge[i],edge=G.A[v].find(x=>x[0]===w);assert(edge);P.push(G.step(P.at(-1),edge));
 }
 const h=G.mul(P.at(-1).slice(1),G.inv(C[end].slice(1))),B=C.map(x=>G.action(h,x));
 assert.equal(G.key(P.at(-1)),G.key(B[end]));
 const F=[...C,...P.slice(1,-1),...B];assert.equal(new Set(F.map(G.key)).size,F.length);
 const N=primeNorms(F);assert(N.bad.every(p=>p===2||p===3));largestNorm=Math.max(largestNorm,N.max);phasesChecked+=F.length;
}
assert.equal(two.size,2);console.log(JSON.stringify({direct:direct.length,translatedBarbells:two.size,phasesChecked,largestNorm}));
