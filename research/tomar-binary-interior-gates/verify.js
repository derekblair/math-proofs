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
const bits=(n)=>{let c=0;for(;n;n&=n-1)c++;return c;};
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
 const shared=blocks.filter(L=>bits(L.reduce((a,x)=>a&labels[x],15))===2);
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
function filterBlocks(lines, p, q, M){
 const codes=M.labels.map((v,i)=>v>>p&1?-1:i).filter(i=>i>=0);
 const index=new Map(codes.map((x,j)=>[x,j]));
 const groups=new Map();
 for(let i=0;i<40;i++)if((M.labels[i]>>p&1)&&!(M.labels[i]>>q&1))groups.set(i,[]);
 for(const L of lines){
  const contact=L.filter(x=>M.labels[x]>>p&1);
  if(contact.length===1&&groups.has(contact[0])){
   const mask=L.filter(x=>x!==contact[0]).reduce((s,x)=>s|(1<<index.get(x)),0);
   groups.get(contact[0]).push(mask);
  }
 }
 return [...groups.values()];
}
function hasOrthogonal(groups,firstOnly=false) {
 if(groups.length!==9||groups.some(g=>g.length!==9))throw Error("bad tangent groups");
 const rows=[],byBlock=Array.from({length:81},()=>[]),path=[];
 function visit(i,covered){
  if(i===9){
   if(firstOnly)return true;
   const k=rows.length;rows.push(path.slice());for(const n of path)byBlock[n].push(k);
   return false;
  }
  for(let j=0;j<9;j++)if(!(covered&groups[i][j])){
   path.push(9*i+j);if(visit(i+1,covered|groups[i][j]))return true;path.pop();
  }
  return false;
 }
 if(visit(0,0))return true;
 if(firstOnly||byBlock.some(r=>!r.length))return false;
 const used=new Uint8Array(81);
 function cover(i){
  if(i===9)return true;
  let min=null;
  for(let j=0;j<81;j++)if(!used[j]){
   const cand=byBlock[j].filter(r=>rows[r].every(x=>!used[x]));
   if(!cand.length)return false;
   if(!min||cand.length<min.length)min=cand;
   if(min.length===1)break;
  }
  for(const r of min){
   for(const q of rows[r])used[q]=1;
   if(cover(i+1))return true;
   for(const q of rows[r])used[q]=0;
  }
  return false;
 }
 return cover(0);
}
function pairTables(M) {
 const pairs=[];
 for(let p=0;p<4;p++)for(let q=p+1;q<4;q++){
  const [r,s]=[0,1,2,3].filter(x=>x!==p&&x!==q);
  const sharedExt=M.exterior.concat(M.shared), tests=[];
  let anyForward=0,anyBackward=0,both=0,noneFirst=0;
  for(const A of M.interior[r]){
   const row=[];
   for(const B of M.interior[s]){
    const lines=sharedExt.concat(A,B);
    const f=hasOrthogonal(filterBlocks(lines,p,q,M)),g=hasOrthogonal(filterBlocks(lines,q,p,M));
    anyForward+=Number(f);anyBackward+=Number(g);both+=Number(f&&g);
    row.push(Number(f&&g));
   }
   tests.push(row);
  }
  pairs.push({p,q,r,s,anyForward,anyBackward,both,tests});
 }
 return pairs;
}

const expected=[[36,36,36,39],[39,39,39,39]];
for(let type=0;type<2;type++){
 const M=setup(type), T=pairTables(M);
 const hash=rows=>rows.map(r=>r.slice().sort((a,b)=>a-b).join(",")).sort().join("|");
 const original=M.interior.map((opts,p)=>{
  const h=hash(blocks.filter(L=>L.reduce((a,x)=>a&M.labels[x],15)===(1<<p)));
  return opts.findIndex(A=>hash(A)===h);
 });
 const perPair=type===0?3:2;
 if(original.join()!==expected[type].join()||
    T.some(o=>o.both!==perPair||o.anyForward!==perPair||o.anyBackward!==perPair||
       !o.tests[original[o.r]][original[o.s]]))
  throw Error("unexpected pair table");
 const n=M.interior[0].length;
 const tmap=new Map(T.map(o=>[o.r+","+o.s,o]));
 let tuples=0;
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(tmap.get("0,1").tests[a][b])
  for(let c=0;c<n;c++)if(tmap.get("0,2").tests[a][c]&&tmap.get("1,2").tests[b][c])
   for(let d=0;d<n;d++)if(tmap.get("0,3").tests[a][d]&&tmap.get("1,3").tests[b][d]&&tmap.get("2,3").tests[c][d]){
    tuples++;
    if([a,b,c,d].join()!==original.join())throw Error("nonprojective matched survivor");
   }
 if(tuples!==1)throw Error("unexpected number of matched survivors");
 console.log({type,choicesPerPlane:n,original,tuples,
  table:T.map(({p,q,anyForward,anyBackward,both})=>[p,q,anyForward,anyBackward,both])});
}
