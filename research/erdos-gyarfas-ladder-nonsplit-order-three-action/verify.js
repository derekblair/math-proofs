"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),E={"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]],"tetra":[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]]};
const A=JSON.parse(fs.readFileSync(process.argv[2]??"charts.json","utf8"));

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

const have=new Set(),summary=[];let all=0;
for(const {word,start,end,bridge}of A){
 const G=graph(word),C=G.phase(word.W),D=bridge.length-1;
 const k=[word.name,word.t,word.swap].join();assert(!have.has(k));have.add(k);
 assert([32,64].includes(D)&&D===C.length&&C[start]&&C[end]);
 assert.equal(bridge[0],C[start][0]);assert.equal(bridge.at(-1),C[end][0]);
 const P=[C[start]];for(let i=1;i<bridge.length;i++){
  const edge=G.A[bridge[i-1]].find(x=>x[0]===bridge[i]);assert(edge);P.push(G.step(P.at(-1),edge));
 }
 const h=G.mul(P.at(-1).slice(1),G.inv(C[end].slice(1))),B=C.map(x=>G.action(h,x));
 assert.equal(G.key(P.at(-1)),G.key(B[end]));
 const S=[...C,...P.slice(1,-1),...B];assert.equal(new Set(S.map(G.key)).size,3*D-1);
 const Q=primeNorms(S);assert(Q.bad.every(p=>[2,3,7,13,19].includes(p)));all+=S.length;
 summary.push({name:word.name,t:word.t,swap:word.swap,D,norm:Q.max,excluded:Q.bad});
}
const expected=[];for(const n of ["ladder","barbell1","barbell2"])for(const t of [0,1,2])for(const swap of [false,true])expected.push([n,t,swap].join());
assert.deepEqual([...have].sort(),expected.sort());console.log(JSON.stringify({charts:summary,phases:all}));
