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


function pLinear(R,n) {
 const A=R.map(r=>r.slice()), pivots=[];
 for(let j=0;j<n;j++){
  let k=pivots.length;
  const i=A.findIndex((r,t)=>t>=k&&r[j]!==0);
  if(i<0)continue;
  [A[i],A[k]]=[A[k],A[i]];
  const scale=A[k][j]; // inverse in F3
  for(let z=j;z<=n;z++)A[k][z]=normalize3(scale*A[k][z]);
  for(let t=0;t<A.length;t++)if(t!==k&&A[t][j]){
   const c=A[t][j];
   for(let z=j;z<=n;z++)A[t][z]=normalize3(A[t][z]-c*A[k][z]);
  }
  pivots.push(j);
 }
 if(A.slice(pivots.length).some(r=>r[n]))return {points:()=>{},rank:pivots.length};
 const free=Array.from({length:n},(_,i)=>i).filter(i=>!pivots.includes(i));
 function points(visit) {
  const x=new Int8Array(n);
  function go(i) {
   if(i===free.length){
    pivots.forEach((j,k)=>{
     const d=A[k];x[j]=normalize3(d[n]-free.reduce((s,f)=>s+d[f]*x[f],0));
    });
    visit(x);return;
   }
   for(let a=0;a<3;a++){x[free[i]]=a;go(i+1);}
  }
  go(0);
 }
 return {points,rank:pivots.length};
}
function local(F,D,h,g) {
 const i=core[h].indexOf(g);
 if(i===0)return [1,0,0];
 if(i===1)return [0,1,0];
 if(i<0)throw Error("group absent from local packet");
 return [F[h][2*(i-2)],F[h][2*(i-2)+1],D[h][i-2]];
}
const mod=normalize3, groupsIndex=Array.from({length:13},(_,i)=>i);
function exactRows(I,rows) {
 const col=new Map(I.map((x,i)=>[x,i]));
 const by=I.map(()=>[]);
 const encoded=rows.map((L,i)=>{
  let m=0n;
  for(const x of L){
   const j=col.get(x);
   if(j===undefined)throw Error("bad class column");
   by[j].push(i);m|=1n<<BigInt(j);
  }
  return m;
 });
 let nodes=0;
 function visit(used,k){
  nodes++;
  if(k===9)return true;
  let best;
  for(let i=0;i<I.length;i++)if(!(used&(1n<<BigInt(i)))){
   const list=by[i].filter(j=>!(encoded[j]&used));
   if(!list.length)return false;
   if(!best||list.length<best.length)best=list;
   if(best.length===1)break;
  }
  return best.some(i=>visit(used|encoded[i],k+1));
 }
 return {yes:visit(0n,0),nodes};
}
function gate(F,D,plane,tag) {
 const B=core[plane], off=groupsIndex.filter(x=>!B.includes(x));
 const matched=tag.length===1, excluded=tag[0];
 const packets=groupsIndex.filter(i=>i!==plane&&(!matched||!core[i].includes(excluded)));
 const columns=packets.flatMap(p=>Array.from({length:9},(_,t)=>t).filter(t=>{
  if(matched)return true;
  const g=core[p].find(x=>B.includes(x));
  const [a,b,c]=local(F,D,p,g);
  return mod(a*Math.floor(t/3)+b*(t%3)+c)!==tag[B.indexOf(g)];
 }).map(t=>9*p+t));
 if(!matched)columns.push(...off.map(g=>117+g));
 if(columns.length!==81)throw Error("incorrect tangent count");
 const rows=[],ranks=[];
 for(const zero of matched?[-1]:off){
  const active=packets.filter(i=>!core[i].includes(zero));
  const n=2*active.length, E=[], tests=[];
  const slots=groupsIndex.filter(g=>g!==excluded||!matched).filter(g=>g!==zero);
  for(const g of slots){
   const inside=B.includes(g);
   const localTerms=[];
   active.forEach((h,i)=>{if(core[h].includes(g))localTerms.push([i,...local(F,D,h,g)])});
   if(localTerms.length!==(inside&&!matched?2:3))throw Error("incorrect local incidence");
   const row=Array(n+1).fill(0);
   row[n]=inside&&!matched?-tag[B.indexOf(g)]:0;
   for(const [i,a,b,c] of localTerms){row[2*i]=mod(a);row[2*i+1]=mod(b);row[n]-=c;}
   row[n]=mod(row[n]);E.push(row);
   tests.push(localTerms.slice(0,2));
  }
  const L=pLinear(E,n);ranks.push(L.rank);
  const val=(x,[i,a,b,c])=>mod(a*x[2*i]+b*x[2*i+1]+c);
  L.points(x=>{
   if(tests.some(([v,w])=>val(x,v)===val(x,w)))return;
   const R=active.map((h,i)=>9*h+3*x[2*i]+x[2*i+1]);
   if(!matched)R.push(117+zero);
   rows.push(R);
  });
 }
 return {...exactRows(columns,rows),classes:rows.length,ranks};
}
function gateTags(F,D,p){
 const Q=core[p];
 const radial=Q.map(g=>[g]);
 const nonradial=Array.from({length:9},(_,t)=>{
  return Q.map(g=>{const [a,b,c]=local(F,D,p,g);return mod(a*Math.floor(t/3)+b*(t%3)+c);});
 });
 return radial.concat(nonradial);
}

function literalAmbient(F,D) {
 const lines=groupsIndex.map(g=>[0,1+3*g,2+3*g,3+3*g]);
 core.forEach((B,h)=>{
  for(let x=0;x<3;x++)for(let y=0;y<3;y++)lines.push(B.map(g=>{
   const [a,b,c]=local(F,D,h,g);
   return 1+3*g+mod(a*x+b*y+c);
  }));
 });
 verifyLines(lines,40);
 return lines;
}
function literalClassCount(F,D,p,tag) {
 const lines=literalAmbient(F,D), P=new Set([0,...core[p].flatMap(g=>[1+3*g,2+3*g,3+3*g])]);
 const L=tag.length===1?[0,1+3*tag[0],2+3*tag[0],3+3*tag[0]]:
  core[p].map((g,i)=>1+3*g+tag[i]);
 const off=[...P].filter(x=>!L.includes(x)), free=Array.from({length:40},(_,x)=>x).filter(x=>!P.has(x));
 const G=off.map(a=>lines.filter(line=>line.includes(a)&&line.filter(x=>P.has(x)).length===1)
  .map(line=>line.reduce((m,x)=>x===a?m:m|(1<<free.indexOf(x)),0)));
 let z=0;
 function visit(i,used){
  if(i===9){z++;return;}
  for(const a of G[i])if(!(a&used))visit(i+1,used|a);
 }
 visit(0,0);return z;
}
function throughOrigin(L) {
 const masks=[];
 for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++)for(let d=c+1;d<13;d++){
  const S=new Set([0,...[a,b,c,d].flatMap(g=>[1+3*g,2+3*g,3+3*g])]);
  const inside=L.filter(B=>B.every(x=>S.has(x)));
  if(inside.length!==13)continue;
  masks.push([a,b,c,d]);
 }
 return masks;
}
for(const F of [form,form.map((f,i)=>i===4?[f[2],f[3],f[0],f[1]]:f)]){
 const L=literalAmbient(F,baseOffsets), subs=throughOrigin(L);
 if(subs.length!==13||groupsIndex.some(g=>subs.filter(S=>S.includes(g)).length!==4))
  throw Error("unexpected origin subplanes");
 const tags=[gateTags(F,baseOffsets,0)[1],gateTags(F,baseOffsets,0)[4]];
 for(const tag of tags)if(gate(F,baseOffsets,0,tag).classes!==literalClassCount(F,baseOffsets,0,tag))
  throw Error("literal comparison failed");
}

const localChoices=[];
for(const a of [1,2])for(const b of [1,2])for(const c of [1,2])for(const d of [1,2])if(mod(a*d-b*c))
 for(let u=0;u<3;u++)for(let v=0;v<3;v++)localChoices.push([[a,b,c,d],[u,v]]);
let failed=0,empty=0,hist={},pass=[];
for(let h=0;h<13;h++){
 const p=h===0?1:0,ring=core[p].find(x=>x>=4&&x<10&&!core[h].includes(x));
 for(const [F,D] of localChoices){
  if(F.join()===form[h].join()&&D.join()===baseOffsets[h].join())continue;
  const now=gate(form.map((v,i)=>i===h?F:v),baseOffsets.map((v,i)=>i===h?D:v),p,[ring]);
  if(now.yes){pass.push({h,F,D,now});continue;}
  failed++;empty+=Number(now.classes===0);
  hist[now.classes]=(hist[now.classes]||0)+1;
 }
}

for(let p=0;p<4;p++){
 const R=gateTags(form,baseOffsets,p).map(t=>gate(form,baseOffsets,p,t));
 if(R.some(r=>!r.yes||r.classes!==648))throw Error("unexpected PG baseline");
}
if(failed!==923||hist[0]!==416||hist[72]!==351||hist[216]!==156||pass.length)
 throw Error("unexpected single packet results");
console.log({baselineGates:52,failed,hist,passes:pass.length});
