"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),E={"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]],"tetra":[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]]};
const {finite,hard}=JSON.parse(fs.readFileSync(process.argv[2]??"finite.json","utf8"));
const generic=JSON.parse(fs.readFileSync(process.argv[3]??"../erdos-gyarfas-ladder-nonsplit-order-three-action/charts.json","utf8"));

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

const tag=({word,p,r})=>[word.name,word.t,word.swap,p,r].join(),proven=new Set();
let phase=0;
for(const z of finite){
 const {word,p,r,start,end,bridge}=z;assert([7,13,19].includes(p));assert(r>0&&r<p&&(r*r+r+1)%p===0);
 const k=tag(z);assert(!proven.has(k));proven.add(k);
 const G=graph(word,p,r),C=G.phase(word.W),D=bridge.length-1;assert([32,64].includes(D)&&D===C.length&&C[start]&&C[end]);
 assert.equal(bridge[0],C[start][0]);assert.equal(bridge.at(-1),C[end][0]);
 const P=[C[start]];for(let i=1;i<bridge.length;i++){
   const e=G.A[bridge[i-1]].find(x=>x[0]===bridge[i]);assert(e);P.push(G.step(P.at(-1),e));
 }
 const h=G.mul(P.at(-1).slice(1),G.inv(C[end].slice(1))),B=C.map(x=>G.action(h,x));
 assert.equal(G.key(P.at(-1)),G.key(B[end]));
 const S=[...C,...P.slice(1,-1),...B];assert.equal(new Set(S.map(G.key)).size,3*D-1);phase+=S.length;
}
const req=[];
for(const {word}of generic){
 if(word.name==="ladder")continue; // no exception at 13 or 19, and adjacent-pair cases at 7 remain open.
 for(const p of [7,13,19]){
  if(p===7&&word.t!==0)continue;
  if(p===19&&(word.name!=="barbell1"||word.t!==2))continue;
  for(let r=1;r<p;r++)if((r*r+r+1)%p===0)req.push(tag({word,p,r}));
 }
}
assert.deepEqual([...proven].sort(),req.sort());
let zero=0;
for(const {p,r,result}of hard){
 assert.equal(p,7);assert([2,4].includes(r));
 const S=Array.from({length:21},(_,i)=>i),R=[0,...S.filter(i=>i>=7)],pow=[1,r,r*r%7];
 const mul=(a,b)=>{const j=Math.floor(a/7),k=Math.floor(b/7);return mod(a%7+pow[j]*(b%7),7)+7*((j+k)%3);};
 const seen=new Map(result.map(z=>[z.g.join(),z.W]));assert.equal(seen.size,result.length);
 const adj=(g,u,v)=>{
  if(u>v)return adj(g,v,u);
  const a=Math.floor(u/21),b=Math.floor(v/21),i=u%21,j=v%21;
  if(b-a===5&&a<5||a<5&&b===a+1&&b<5)return i===j;
  return a>=5&&b===a+1&&b<10&&mul(i,g[a-5])===j;
 };
 let n=0;
 for(const a of R)for(const b of R)for(const c of R)for(const d of R){
  const g=[a,b,c,d];if(g.find(z=>z!==0)!==7||g.find(z=>z%7!==0)%7!==1)continue;
  if(g.slice(1).some((v,i)=>mul(g[i],v)!==mul(v,g[i])))continue;
  if(!g.some(u=>g.some(v=>mul(u,v)!==mul(v,u))))continue;
  n++;const h=seen.get(g.join());assert(h&&g[h.square]===0&&h.d===12&&h.bridge.length===13);
  const x=h.square,C=[x,x+1,x+6,x+5];
  assert.deepEqual(h.first,C.map(i=>i*21));const s=h.second[0]%21;assert(s!==0);
  assert.deepEqual(h.second,C.map(i=>i*21+s));
  assert(h.first.includes(h.bridge[0])&&h.second.includes(h.bridge.at(-1)));
  assert(h.bridge.slice(1).every((v,i)=>adj(g,h.bridge[i],v)));
  const W=[...h.first,...h.second,...h.bridge.slice(1,-1)];
  assert.equal(new Set(W).size,W.length);zero++;
 }
 assert.equal(n,result.length);assert.equal(n,14);
}
assert.equal(finite.length,36);assert.equal(zero,28);
console.log(JSON.stringify({finite:finite.length,phases:phase,zeroSquareCases:zero,rootCases:hard.map(x=>x.r)}));
