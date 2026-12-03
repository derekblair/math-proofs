// Linear per start scan and cyclic-sum transfer for odd-cover defects.
const assert=require("node:assert/strict");
const B=[[27,23],[23,16],[16,27],[9,12],[12,17],[17,14],[14,3],[3,9],
 [15,13],[13,28],[28,2],[2,11],[11,15],[4,26],[26,5],[5,18],[18,1],[1,4],
 [21,25],[25,10],[10,21],[6,8],[8,19],[19,7],[7,20],[20,6],[24,0],[0,22],[22,24]];
const W=[0,24,22,23,27,16,15,13,28,2,11,12,17,14,3,9,10,25,21,20,7,6,8,19,18,5,26,4,1];
function adj(n,edges) {
 const out=Array.from({length:n},()=>[]);
 for(const [u,v] of edges){out[u].push(v);out[v].push(u);}
 return out;
}
function scan(G,a){
 const n=G.length,active=new Uint8Array(n),far=new Int32Array(n),size=new Int32Array(n),mark=new Uint8Array(n);
 let odd=0;
 const contributes=(x,m)=>x%2===1&&!m?1:0;
 function insert(z){
   const [u,v]=G[z].filter(x=>active[x]);
   active[z]=1;
   let s=1,m=z===a,uEnd=z,vEnd=z;
   if(u!==undefined){
     uEnd=far[u];s+=size[u];m||=!!mark[u];
     odd-=contributes(size[u],mark[u]);
   }
   if(v!==undefined&&uEnd!==v){
     vEnd=far[v];s+=size[v];m||=!!mark[v];
     odd-=contributes(size[v],mark[v]);
   }
   odd+=contributes(s,m);
   // If both neighbours belonged to one path, this insertion closes its full
   // blue cycle. No remaining inactive vertex can touch that component.
   if(v===undefined||uEnd!==v){
     far[uEnd]=vEnd;far[vEnd]=uEnd;
     size[uEnd]=size[vEnd]=s;mark[uEnd]=mark[vEnd]=Number(m);
   }
   return odd-contributes(s,m);
 }
 insert(a);insert((a+n-1)%n);
 const records=[];
 for(let k=n-2;k>=1;k--)records[k]=insert((a+k)%n);
 return records;
}
function literal(G,a,k){
 const n=G.length,b=(a+k)%n,visited=new Set();
 for(let i=1;i<k;i++)visited.add((a+i)%n);
 let d=0;
 for(let i=0;i<n;i++)if(!visited.has(i)){
   const q=[i];visited.add(i);
   for(let j=0;j<q.length;j++)for(const u of G[q[j]])if(!visited.has(u)){
     q.push(u);visited.add(u);
   }
   if(q.length%2&&!q.includes(a)&&!q.includes(b))d++;
 }
 return d;
}
const id=(x,r)=>29*r+(x+28)%29;
let intervals=0,witnesses=0, minD=Infinity;
for(let r=1;r<=9;r++){
 const n=29*r, E=[];
 for(let i=0;i<r;i++)for(const [x,y] of B)E.push([id(x,i),id(y,i)]);
 const G=adj(n,E);
 assert(G.every((a,i)=>a.length===2&&a.every(j=>(i+1)%n!==j&&(j+1)%n!==i)));
 for(let a=0;a<n;a++){
   const vals=scan(G,a);
   for(let k=1;k<=n-2;k++){
     const outside=n-1-k,d=vals[k];
     assert.equal(d,literal(G,a,k));intervals++;
     assert(d>=Math.max(1,7*(Math.floor(outside/29)-1)));
     minD=Math.min(d,minD);
   }
 }
 const all=new Set();
 for(let s=0;s<(1<<r);s++){
   const C=[];
   for(let i=0;i<r;i++){
     if(s>>i&1)C.push(...W.slice().reverse().map(x=>id(x,i)));
     else for(let j=0;j<29;j++)C.push(29*i+j);
   }
   assert.equal(C.length,n);assert.equal(new Set(C).size,n);
   assert(C.every((u,j)=>{const v=C[(j+1)%n];return G[u].includes(v)||(u+1)%n===v||(v+1)%n===u;}));
   all.add(C.join(","));
 }
 assert.equal(all.size,1<<r);witnesses+=all.size;
}
let seed=324852;
const rn=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
let randomIntervals=0;
for(let t=0;t<100;t++){
 const n=3+rn(49),order=Array.from({length:n},(_,i)=>i),E=[];
 for(let i=n-1;i;i--){const j=rn(i+1);[order[i],order[j]]=[order[j],order[i]];}
 for(let i=0;i<n;){
   const rem=n-i;let k=rem<6?rem:3+rn(rem-5);
   for(let j=0;j<k;j++)E.push([order[i+j],order[i+(j+1)%k]]);
   i+=k;
 }
 const G=adj(n,E);
 for(let a=0;a<n;a++){
   const vals=scan(G,a);
   for(let k=1;k<=n-2;k++){assert.equal(vals[k],literal(G,a,k));randomIntervals++;}
 }
}
console.log({intervals,witnesses,minD,randomIntervals});

const LINKS=[16,23,27];
function crossGraph(r){
 const E=[];
 for(let i=0;i<r;i++)for(let j=0;j<B.length;j++){
  const [u,v]=B[j];
  E.push([id(u,i),id(v,LINKS.includes(j)?(i+1)%r:i)]);
 }
 return adj(29*r,E);
}
function components(G){
 const seen=new Set(),out=[];
 for(let x=0;x<G.length;x++)if(!seen.has(x)){
  const q=[x];seen.add(x);
  for(let j=0;j<q.length;j++)for(const y of G[q[j]])if(!seen.has(y)){q.push(y);seen.add(y);}
  out.push(q);
 }
 return out;
}
function redBoundary(S,n){let b=0;for(let i=0;i<n;i++)if(S.has(i)!==S.has((i+1)%n))b++;return b;}
const threePairs=LINKS.map(j=>B[j]);
assert(threePairs.every(([x,y])=>Math.abs(W.indexOf(x)-W.indexOf(y))!==1));
let certified={fastDefects:0,literalDefects:0,intervalCuts:0,localUnions:0,witnesses:0,maximalLinkSize:0};
for(let r=2;r<=8;r++){
 const G=crossGraph(r),n=G.length,cc=components(G);
 assert(G.every((a,i)=>a.length===2&&a[0]!==a[1]&&a.every(j=>i!==j&&(i+1)%n!==j&&(j+1)%n!==i)));
 const local=cc.filter(S=>new Set(S.map(v=>Math.floor(v/29))).size===1),foreign=cc.filter(S=>!local.includes(S));
 assert.equal(local.length,4*r);assert.equal(foreign.length,3);
 for(const S of foreign){
  assert.equal(new Set(S.map(v=>Math.floor(v/29))).size,r);
  certified.maximalLinkSize=Math.max(certified.maximalLinkSize,S.length);
 }
 assert(foreign.some(S=>S.includes(id(0,0)))&&foreign.some(S=>S.includes(id(1,0))));
 if(r===3){
  const z=local.filter(S=>Math.floor(S[0]/29)===0);assert.equal(z.length,4);
  for(let j=1;j<16;j++){
   const S=new Set(z.flatMap((C,i)=>j>>i&1?C:[]));
   assert(!S.has(0)&&!S.has(28));assert(redBoundary(S,29)>=6);certified.localUnions++;
  }
 }
 for(let a=0;a<n;a++){
  const v=scan(G,a);
  for(let k=1;k<=n-2;k++){
   const d=v[k],L=n-k-1;
   assert(d>=Math.max(1,4*(Math.floor(L/29)-1)));certified.fastDefects++;
   if(r<=3){assert.equal(d,literal(G,a,k));certified.literalDefects++;}
  }
  let cut=0;
  for(let t=0;t<n-1;t++){
   const u=(a+t)%n;
   for(const y of G[u])cut+=(y-a+n)%n<t?-1:1;
   if(t>0&&t<n-2){
    assert(cut>=4);certified.intervalCuts++;
    if(r===3){
     const S=new Set(Array.from({length:t+1},(_,i)=>(i+a)%n));
     assert.equal(cut,[...S].reduce((b,u)=>b+G[u].filter(v=>!S.has(v)).length,0));
    }
   }
  }
 }
 const all=new Set();
 for(let s=0;s<(1<<r);s++){
  const C=[];
  for(let i=0;i<r;i++){
   if(s>>i&1)C.push(...W.slice().reverse().map(x=>id(x,i)));
   else for(let j=0;j<29;j++)C.push(29*i+j);
  }
  assert.equal(new Set(C).size,n);
  assert(C.every((u,j)=>{const v=C[(j+1)%n];return G[u].includes(v)||(u+1)%n===v||(v+1)%n===u;}));
  all.add(C.join(","));
 }
 assert.equal(all.size,1<<r);certified.witnesses+=all.size;
}
console.log(certified);
