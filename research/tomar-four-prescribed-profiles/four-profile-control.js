"use strict";

const n=8,V=Array.from({length:n},(_,i)=>i);
const allE=V.flatMap(a=>V.filter(b=>b>a).map(b=>[a,b]));
const edgeId=V.map(a=>V.map(b=>allE.findIndex(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b))));
const bit=i=>1<<i;
const norm=A=>A.reduce((m,k)=>m|bit(k),0);
const K=(1<<28)-1;
const perms=[];
function perm(p,used){
 if(p.length===n){perms.push(allE.map(([x,y])=>edgeId[p[x]][p[y]]));return;}
 for(const i of V)if(!(used>>i&1))perm(p.concat(i),used|bit(i));
}
perm([],0);
const seen=new Set(),shapes=[];
const degree=V.map(()=>3);
function pick(i,options,k,L,go){
 if(!k){go(L);return;}
 for(let j=i;j<=options.length-k;j++)pick(j+1,options,k-1,L.concat(options[j]),go);
}
function gen(i,edges){
 if(i===n){
  const m=norm(edges);
  if(seen.has(m)) return;
  const orbit=new Set(perms.map(p=>norm(edges.map(x=>p[x]))));
  for(const x of orbit)seen.add(x);
  shapes.push({edges,orbit:orbit.size});
  return;
 }
 const opts=V.filter(j=>j>i&&degree[j]>0);
 pick(0,opts,degree[i],[],L=>{
  for(const j of L)degree[j]--;
  gen(i+1,edges.concat(L.map(j=>edgeId[i][j])));
  for(const j of L)degree[j]++;
 });
}
gen(0,[]);
function factors(edges){
 const rem=K^norm(edges), rows=[];
 function matching(S,E){
  if(!S){rows.push(E);return;}
  const a=31-Math.clz32(S&-S),rest=S^bit(a);
  for(let b=a+1;b<n;b++)if(rest>>b&1&&rem>>edgeId[a][b]&1){
   matching(rest^bit(b),E|bit(edgeId[a][b]));
  }
 }
 matching(255,0);
 let count=0;
 function search(left){
  if(!left){count++;return;}
  const e=left&-left;
  for(const m of rows)if((m&left)===m&&(m&e))search(left^m);
 }
 search(rem);return count;
}
function packets(edges){
 const rows=[];
 const edgeMask=k=>allE[k].reduce((s,v)=>s|bit(v),0);
 pick(0,edges,4,[],G=>{
  if(G.some(x=>G.filter(y=>y!==x&&(edgeMask(x)&edgeMask(y))).length>1))return;
  rows.push(norm(G));
 });
 let count=0;
 function search(left){
  if(!left){count++;return;}
  const e=left&-left;
  for(const m of rows)if((m&left)===m&&(m&e))search(left^m);
 }
 search(norm(edges));return count;
}
const answer=shapes.map(s=>({edges:s.edges.map(i=>allE[i]),orbit:s.orbit,factorizations:factors(s.edges),partitions:packets(s.edges)}));

const pts=[];
for(let i=1;i<81;i++){
 const q=Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3);
 if(q.find(a=>a)===1)pts.push(q);
}
const key=q=>{const b=q.find(a=>a);return q.map(x=>x*b%3).join("");};
const index=new Map(pts.map((q,i)=>[key(q),i]));
const blocks=new Map();
for(let a=0;a<40;a++)for(let b=a+1;b<40;b++){
 const u=pts[a],v=pts[b];
 const sum=k=>index.get(key(u.map((x,i)=>(x+k*v[i])%3)));
 const L=[a,b,sum(1),sum(2)].sort((x,y)=>x-y);
 blocks.set(L.join(","),L);
}
if(blocks.size!==130)throw Error("bad PG3 line count");
const fixtures=[];
for(const normal of [
 [[0,1,0,0],[0,0,1,0],[0,0,0,1],[0,1,1,1]],
 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
]){
 const depth=pts.map(x=>normal.filter(a=>a.reduce((s,z,i)=>s+z*x[i],0)%3===0).length);
 const counts=Array.from({length:5},(_,i)=>depth.filter(d=>d===i).length);
 const profile={};
 for(const L of blocks.values()){
  const c=L.map(x=>depth[x]).sort((a,b)=>a-b).join("");
  profile[c]=(profile[c]||0)+1;
 }
 fixtures.push({counts,profile});
}
const lat=[],a=[];
function latin(i){
 if(i===9){lat.push(a.slice());return;}
 const row=Math.floor(i/3),col=i%3;
 for(let x=0;x<3;x++){
  if(a.slice(3*row).includes(x)||a.some((y,k)=>y===x&&k%3===col))continue;
  a.push(x);latin(i+1);a.pop();
 }
}
latin(0);
const oa3=lat.reduce((n,p)=>n+lat.filter(q=>new Set(p.map((x,i)=>3*x+q[i])).size===9).length,0);

const count=answer.reduce((a,b)=>a+b.orbit,0);
if(count!==19355||answer.length!==6||
 answer.map(a=>a.factorizations).join()!=="24,8,6,4,12,6"||
 answer.map(a=>a.partitions).join()!=="1350,668,533,484,440,441"||
 fixtures[0].counts.join()!=="9,12,18,0,1"||fixtures[1].counts.join()!=="8,16,12,4,0"||
 oa3!==72)throw Error("unexpected profile control");
console.log({count,fixtures,oa3,answer});
