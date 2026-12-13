"use strict";
const { readFileSync } = require('node:fs');
const { join } = require('node:path');
const witness = JSON.parse(readFileSync(process.argv[2] ?? join(__dirname, '../THREE-WITNESS.json'), 'utf8'));

const key=t=>t.slice().sort((a,b)=>a-b).join(",");
function generate(w,L){
 const off=w.labels.map((P,i)=>P.reduce((s,x,j)=>s+x*L[j],0)%3?i:-1).filter(i=>i>=0);
 const triples=off.map(i=>w.parallel[i]);
 const pm=triples.map(row=>row.map(t=>t.reduce((s,v)=>s|(1<<v),0)));
 const B=Array.from({length:81},(_,i)=>1n<<BigInt(i));
 const classes=[],byBlock=Array.from({length:81},()=>[]);
 function trans(i,used,chosen){
  if(i===9){
   const blocks=chosen.map((j,k)=>9*k+j),mask=blocks.reduce((a,i)=>a|B[i],0n);
   const which=classes.length;
   classes.push({row:chosen.map((j,k)=>triples[k][j]),mask,blocks});
   for(const b of blocks)byBlock[b].push(which);
   return;
  }
  for(let j=0;j<9;j++)if(!(used&pm[i][j])){
   chosen.push(j);trans(i+1,used|pm[i][j],chosen);chosen.pop();
  }
 }
 trans(0,0,[]);
 const res=[];
 const all=(1n<<81n)-1n;
 let chosen=[];
 function cover(used){
  if(used===all){res.push(chosen.slice());return;}
  let options;
  for(let i=0;i<81;i++)if(!(used&B[i])){
   const cand=byBlock[i].filter(j=>!(used&classes[j].mask));
   if(!cand.length)return;
   if(!options||options.length>cand.length)options=cand;
   if(options.length===1)break;
  }
  for(const j of options){
   chosen.push(j);cover(used|classes[j].mask);chosen.pop();
  }
 }
 cover(0n);
 return {classes,res};
}

function analyze(resolutions){
 const tkey=t=>t.slice().sort((a,b)=>a-b).join(",");
 const masks=resolutions.map(r=>r.map(c=>new Set(c.map(tkey))));
 const edges=new Map(), degrees=[];
 const key=(a,i,b,j)=>[a,i,b,j].join(",");
 for(let a=0;a<3;a++)for(let b=a+1;b<3;b++){
  const dist={};
  for(let i=0;i<9;i++)for(let j=0;j<9;j++){
   const shared=[...masks[a][i]].filter(t=>masks[b][j].has(t)).length;
   if(shared>1)throw Error("incompatible input");
   if(!shared)edges.set(key(a,i,b,j),[]);
   dist[shared]=(dist[shared]||0)+1;
  }
  degrees.push(dist);
 }
 const triangles=[];
 for(let i=0;i<9;i++)for(let j=0;j<9;j++)for(let k=0;k<9;k++){
  const e=[key(0,i,1,j),key(0,i,2,k),key(1,j,2,k)];
  if(!e.every(x=>edges.has(x)))continue;
  let mask=0n;
  const numbers=Array.from(edges.keys());
  for(const x of e){edges.get(x).push(triangles.length);mask|=1n<<BigInt(numbers.indexOf(x));}
  triangles.push({points:[i,j,k],mask});
 }
 const hist={};
 for(const e of edges.values())hist[e.length]=(hist[e.length]||0)+1;
 const byEdge=[...edges.values()];
 let calls=0;
 function search(used){
  calls++;
  if(used===(1n<<81n)-1n)return [];
  let best=null;
  for(let j=0;j<81;j++)if(!(used&(1n<<BigInt(j)))){
   const options=byEdge[j].filter(i=>!(triangles[i].mask&used));
   if(!options.length)return null;
   if(!best||options.length<best.length)best=options;
  }
  for(const i of best){
   const tail=search(used|triangles[i].mask);
   if(tail)return [triangles[i].points,...tail];
  }
  return null;
 }
 const decomposition=search(0n);
 return {degrees,edges:edges.size,triangles:triangles.length,hist,calls,decomposition,
  missingEdge:[...edges].find(([k,v])=>!v.length)?.[0]||null};
}

function compatibility(w, data){
 const keys=w.parallel.flat().map(key);
 const index=new Map(keys.map((k,i)=>[k,i]));
 const enc=data.map(({classes,res})=>res.map(ids=>{
  const out=new Int8Array(117).fill(-1);
  ids.forEach((j,i)=>classes[j].forEach(t=>out[index.get(key(t))]=i));
  return out;
 }));
 function adj(a,b){
  const m=new Uint16Array(9).fill(511);
  for(let i=0;i<117;i++){
   const x=a[i],y=b[i];
   if(x<0||y<0)continue;
   const bit=1<<y;
   if(!(m[x]&bit))return null;
   m[x]^=bit;
  }
  return m;
 }
 return enc.map((list,s)=>enc.map((other,t)=>s<t?list.map(a=>{
  const row=new Map();
  other.forEach((b,j)=>{
   const m=adj(a,b);
   if(m)row.set(j,m);
  });
  return row;
 }):null));
}
function allTriples(w,data){
 const C=compatibility(w,data), A=C[0][1], B=C[0][2], D=C[1][2];
 const counts=[A,B,D].map(x=>x.reduce((s,r)=>s+r.size,0));
 let triangleCandidates=0, everyEdge=0, success=0, first=null, minUnsupported=Infinity;
 for(let i=0;i<A.length;i++)for(const [j,ab] of A[i])for(const [k,bc] of D[j]){
  const ac=B[i].get(k); if(!ac)continue;
  triangleCandidates++;
  const supportedAB=new Uint16Array(9),supportedAC=new Uint16Array(9),supportedBC=new Uint16Array(9);
  for(let a=0;a<9;a++)for(let b=0;b<9;b++)if(ab[a]>>b&1){
   const common=ac[a]&bc[b];
   if(common) supportedAB[a]|=1<<b;
   supportedAC[a]|=common;
   supportedBC[b]|=common;
  }
  let fail=0;
  for(const [e,f] of [[ab,supportedAB],[ac,supportedAC],[bc,supportedBC]])for(let r=0;r<9;r++){
   let n=e[r]^f[r];
   for(;n;n&=n-1)fail++;
  }
  minUnsupported=Math.min(minUnsupported,fail);
  if(fail)continue;
  everyEdge++;
  const outs=[i,j,k].map((id,s)=>data[s].res[id].map(c=>data[s].classes[c]));
  const result=analyze(outs);
  if(result.decomposition){
   success++;
   if(!first)first={i,j,k,result,outs};
  }
 }
 return {counts,triangleCandidates,everyEdge,success,first,minUnsupported};
}

const pairs = new Set();
for (const row of witness.parallel) {
 const covered = row.flat();
 if(row.length!==9 || new Set(covered).size!==27 || covered.some(x=>x<0||x>=27)) throw Error("Bad parallel class");
 for(const t of row) for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
  const id=key([t[i],t[j]]);
  if(pairs.has(id))throw Error("Repeated STS pair");
  pairs.add(id);
 }
}
if(pairs.size!==351||witness.labels.length!==13)throw Error("Bad STS or labeling");
const normals=[];
const seen=new Set();
for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(let z=0;z<3;z++){
 const u=[x,y,z], a=u.find(i=>i);
 if(!a)continue;
 const v=u.map(t=>a*t%3), id=v.join("");
 if(!seen.has(id)){seen.add(id);normals.push(v);}
}
if(seen.size!==13||witness.labels.some(p=>!seen.has(p.join("")))||new Set(witness.labels.map(p=>p.join(""))).size!==13)throw Error("Invalid point labels");
const resolved=normals.map(L=>{
 const {classes,res}=generate(witness,L);
 return {L,classes:classes.map(c=>c.row),res};
});
const eligible=resolved.filter(d=>d.res.length);
const sizes=eligible.map(({L,classes,res})=>[L.join(""),classes.length,res.length]);
if(JSON.stringify(sizes)!=='[["001",324,2295],["010",162,72],["011",135,375],["012",162,171]]')throw Error("Unexpected resolution counts");
const triples=[];
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++){
 const inputs=[eligible[i],eligible[j],eligible[k]];
 const result=allTriples(witness,inputs);
 triples.push({lines:inputs.map(d=>d.L.join("")),counts:result.counts,
   compatible:result.triangleCandidates,minimumUnsupported:Number.isFinite(result.minUnsupported)?result.minUnsupported:null,
   allEdgesSupported:result.everyEdge,decomposable:result.success});
}
if(triples.map(r=>r.compatible).join()!=="54,0,54,0"||
   triples.map(r=>r.minimumUnsupported).join()!=="9,,9,"||
   triples.some(r=>r.allEdgesSupported||r.decomposable))throw Error("Unexpected external closure census");
function componentSizes(normal){
 const neighbors=Array.from({length:27},()=>new Set());
 witness.labels.forEach((P,i)=>{
  if(P.reduce((s,x,j)=>s+x*normal[j],0)%3)return;
  for(const t of witness.parallel[i])for(const x of t)for(const y of t)if(x!==y)neighbors[x].add(y);
 });
 const visited=new Set(), sizes=[];
 for(let x=0;x<27;x++){
  if(visited.has(x))continue;
  const queue=[x];
  visited.add(x);
  for(const y of queue)for(const z of neighbors[y])if(!visited.has(z)){
   visited.add(z);
   queue.push(z);
  }
  sizes.push(queue.length);
 }
 return sizes;
}
const components=eligible.map(d=>componentSizes(d.L));
if(components.some(c=>c.join()!=="9,9,9"))throw Error("Unexpected line-graph components");
console.log(JSON.stringify({sizes,triples,components},null,2));
