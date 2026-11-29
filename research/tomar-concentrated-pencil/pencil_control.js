"use strict";

const vars=[0,1,2,3], masks=[];
for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)masks.push((1<<a)|(1<<b));
const d=mask=>4+masks.indexOf(mask), z=i=>10+i;
const parts=[3,5,9];
const core=[];
for(const a of vars)core.push([a,...masks.filter(m=>m>>a&1).map(d)]);
for(const [i,u] of parts.entries()){
 const v=15^u, j=[0,1,2].filter(k=>k!==i);
 core.push([z(j[0]),z(j[1]),d(u),d(v)]);
 core.push([z(i),d(u),...vars.filter(a=>v>>a&1)]);
 core.push([z(i),d(v),...vars.filter(a=>u>>a&1)]);
}
const normalize3=x=>(x%3+3)%3;
function verifyLines(lines,n){
 const seen=new Set();
 for(const B of lines){
  if(B.length!==4||new Set(B).size!==4)throw Error("bad line");
  for(let i=0;i<4;i++)for(let j=0;j<i;j++){
   const e=Math.min(B[i],B[j])*n+Math.max(B[i],B[j]);
   if(seen.has(e))throw Error("repeated pair");
   seen.add(e);
  }
 }
 if(seen.size!==n*(n-1)/2)throw Error("missing pair");
}
function inflate(changes) {
 const lines=Array.from({length:13},(_,i)=>[0,1+3*i,2+3*i,3+3*i]);
 core.forEach((B,i)=>{
  const k=changes.includes(i)?-1:1;
  for(let x=0;x<3;x++)for(let y=0;y<3;y++){
   const values=[x,y,normalize3(x+k*y),normalize3(x-k*y)];
   lines.push(B.map((g,j)=>1+3*g+values[j]));
  }
 });
 verifyLines(lines,40);
 return lines;
}
function interiorRank(core,forms){
 const A=[];
 for(const [i,B] of core.entries()){
  const [a,b,c,d]=B;
  const [m,n,k,l]=forms[i];
  let row=Array(13).fill(0);
  row[c]=1;row[a]=normalize3(-m);row[b]=normalize3(-n);A.push(row);
  row=Array(13).fill(0);
  row[d]=1;row[a]=normalize3(-k);row[b]=normalize3(-l);A.push(row);
 }
 let rank=0;
 for(let j=0;j<13;j++){
  const p=A.findIndex((x,i)=>i>=rank&&x[j]!==0);
  if(p<0)continue;
  [A[rank],A[p]]=[A[p],A[rank]];
  for(let k=rank+1;k<A.length;k++)if(A[k][j]!==0){
   const scale=A[k][j]*A[rank][j];
   for(let t=j;t<13;t++)A[k][t]=normalize3(A[k][t]-scale*A[rank][t]);
  }
  rank++;
 }
 return 13-rank;
}
verifyLines(core,13);
const controls=[];
for(const changes of [[],[4],[4,7],[4,7,10]]){
 const L=inflate(changes);
 const forms=core.map((_,i)=>changes.includes(i)?[1,-1,1,1]:[1,1,1,-1]);
 controls.push({changes,lines:L.length,kernel:interiorRank(core,forms)});
}
const colors=[];
for(let i=0;i<8;i++) {
 const orbit=new Set();
 for(let x=0;x<8;x++) {
  const flips=((x>>0&1)^(x>>1&1))|(((x>>0&1)^(x>>2&1))<<1)|(((x>>1&1)^(x>>2&1))<<2);
  orbit.add(i^flips);
 }
 colors.push(Math.min(...orbit));
}
"use strict";

const P=[];
for(let i=1;i<81;i++){
 const q=Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3);
 if(q.find(a=>a)===1)P.push(q);
}
const key=q=>{const t=q.find(a=>a);return q.map(x=>x*t%3).join("");};
const pos=new Map(P.map((q,i)=>[key(q),i]));
const seen=new Map();
for(let a=0;a<40;a++)for(let b=a+1;b<40;b++){
 const u=P[a],v=P[b],sum=k=>pos.get(key(u.map((x,i)=>(x+k*v[i])%3)));
 const L=[a,b,sum(1),sum(2)].sort((x,y)=>x-y);seen.set(L.join(","),L);
}
const blocks=[...seen.values()];
const normalTypes=[
 [[0,1,0,0],[0,0,1,0],[0,0,0,1],[0,1,1,1]],
 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]],
];
const weight=(n)=>{let c=0;for(;n;n&=n-1)c++;return c;};
function perms(n) {
 const result=[];
 function rec(row,mask){
  if(row.length===n){result.push(row);return;}
  for(let i=0;i<n;i++)if(!(mask>>i&1))rec(row.concat(i),mask|1<<i);
 }
 rec([],0);return result;
}
const lat=[];
function latin(a) {
 const i=a.length;
 if(i===9){lat.push(a);return;}
 const row=Math.floor(i/3),col=i%3;
 for(let x=0;x<3;x++){
  if(a.slice(3*row).includes(x)||a.some((y,k)=>y===x&&k%3===col))continue;
  latin(a.concat(x));
 }
}
latin([]);
const oa3=lat.flatMap(a=>lat.filter(b=>new Set(a.map((x,i)=>3*x+b[i])).size===9).map(b=>[a,b]));
function setup(type) {
 const normals=normalTypes[type];
 const labels=P.map(x=>normals.reduce((m,n,i)=>m|
  (n.reduce((a,y,j)=>a+y*x[j],0)%3===0?1<<i:0),0));
 const point=m=>P.map((_,i)=>i).filter(i=>labels[i]===m);
 const exterior=blocks.filter(L=>L.reduce((a,x)=>a&labels[x],15)===0);
 const shared=blocks.filter(L=>weight(L.reduce((a,x)=>a&labels[x],15))===2);
 const interior=[0,1,2,3].map(p=>{
  const X=point(1<<p);
  const other=[0,1,2,3].filter(x=>x!==p);
  const rows=other.map(q=>point((1<<p)|(1<<q)));
  if(type===0){
   return oa3.map(([a,b])=>{
    const [I,J,K]=rows;
    return [[...X,...point(15)],...I.flatMap((i,x)=>J.map((j,y)=>[i,j,K[a[3*x+y]],X[b[3*x+y]]]))];
   });
  }
  const out=[];
  for(let z=0;z<2;z++)for(const S of perms(4)){
   const ys=S.map((u,i)=>{
    const j=i>>1,k=i&1;
    return [X[u],rows[0][j],rows[1][k],rows[2][j^k^z]];
   });
   for(const [i,q] of other.entries()){
    const h=point(15^(1<<q))[0];
    for(const x of rows[i])ys.push([x,h,...X.filter(w=>!ys.slice(0,4).some(row=>row.includes(w)&&row.includes(x)))]);
   }
   out.push(ys);
  }
  return out;
 });
 return {labels,exterior,shared,interior};
}

const M=setup(0), O=M.labels.indexOf(15);
const zGroups=M.exterior.filter(L=>L.includes(O)).map(L=>L.filter(x=>x!==O));
const zero=zGroups.map(G=>new Set(G));
const Z=parts.map(u=>{
 const L=M.exterior.find(L=>L.filter(x=>M.labels[x]===0).length===2&&L.some(x=>M.labels[x]===u));
 const X=L.filter(x=>!M.labels[x]);
 return zGroups[zero.findIndex(G=>X.every(x=>!G.has(x)))];
});
const groups=[...vars.map(i=>1<<i),...masks].map(m=>M.labels.flatMap((v,i)=>v===m?[i]:[])).concat(Z);
if(groups.some(g=>g.length!==3))throw Error("bad projective radial groups");
const form=core.map(B=>{
 const rows=new Map();
 for(const L of blocks){
  if(B.some(g=>!groups[g].some(v=>L.includes(v))))continue;
  const [x,y,z,w]=B.map(g=>groups[g].findIndex(v=>L.includes(v)));
  rows.set(3*x+y,[z,w]);
 }
 if(rows.size!==9)throw Error("incorrect quotient block");
 const slopes=[0,1].flatMap(i=>[
  normalize3(rows.get(3)[i]-rows.get(0)[i]),normalize3(rows.get(1)[i]-rows.get(0)[i])
 ]);
 for(const [k,[z,w]] of rows) {
  const [a,b,c,d]=slopes,x=Math.floor(k/3),y=k%3;
  if(z!==normalize3(rows.get(0)[0]+a*x+b*y)||w!==normalize3(rows.get(0)[1]+c*x+d*y))throw Error("not affine");
 }
 return slopes;
});
const kernel=interiorRank(core,form);
if(kernel!==3)throw Error("incorrect actual projective rank");
const perturbations=form.map((v,i)=>interiorRank(core,form.map((x,j)=>j===i?[v[2],v[3],v[0],v[1]]:x)));

function affineFeasible(F,offset) {
 const A=[];
 for(const [i,[a,b,c,d]] of core.entries()){
  const [m,n,k,l]=F[i],row=Array(14).fill(0),col=Array(14).fill(0);
  row[c]=1;row[a]=normalize3(-m);row[b]=normalize3(-n);row[13]=offset[i][0];
  col[d]=1;col[a]=normalize3(-k);col[b]=normalize3(-l);col[13]=offset[i][1];
  A.push(row,col);
 }
 let rank=0;
 for(let j=0;j<13;j++){
  const p=A.findIndex((r,i)=>i>=rank&&r[j]);
  if(p<0)continue;
  [A[p],A[rank]]=[A[rank],A[p]];
  for(let i=rank+1;i<A.length;i++)if(A[i][j]){
   const scale=A[i][j]*A[rank][j];
   for(let k=j;k<14;k++)A[i][k]=normalize3(A[i][k]-scale*A[rank][k]);
  }
  rank++;
 }
 return !A.slice(rank).some(r=>r[13]);
}
// The actual labels may induce offsets. Extract them without reusing the slope calculation.
const baseOffsets=core.map(B=>{
 const L=blocks.find(L=>L.includes(groups[B[0]][0])&&L.includes(groups[B[1]][0]));
 return B.slice(2).map(g=>groups[g].findIndex(x=>L.includes(x)));
});
const consistent=affineFeasible(form,baseOffsets);
const disturbed=core.map((_,i)=>affineFeasible(form,baseOffsets.map((v,j)=>j===i?[normalize3(v[0]+1),v[1]]:v)));

if(controls.some(c=>c.lines!==130)||colors.join()!=="0,1,1,0,1,0,0,1"||
 !consistent||disturbed.some(Boolean)||perturbations.some(x=>x!==2))
 throw Error("unexpected concentrated control");
console.log({quotient:core,zeroParityRepresentatives:[0,1],controls,
 originalProjectiveKernel:kernel,oneSlopeSwapKernels:perturbations,
 originalOffsetsConsistent:consistent,oneOffsetChangeConsistent:disturbed});
