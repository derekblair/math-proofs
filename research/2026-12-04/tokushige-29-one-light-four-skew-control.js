#!/usr/bin/env node
'use strict';
// Usage: node tokushige-29-one-light-four-skew-control.js <length11-atlas.json>

const N=81, DS = [...Array(N)].map((_,x)=>[x%3,(x/3|0)%3,(x/9|0)%3,x/27|0]);
const diff=(a,b)=>(a+3-b)%3;
const marks=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const cache=new Array(N**3);
const desc=new Int8Array(27).fill(99);
for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
 let rep=-1,missing=-1;
 if(a===b&&a===c)continue;
 if(a!==b&&a!==c&&b!==c){desc[a*9+b*3+c]=0;continue;}
 rep=(a===b||a===c)?a:b;
 missing=3-a-b-c+rep; 
 const x=Math.min(rep,missing),y=Math.max(rep,missing);
 desc[a*9+b*3+c]=(rep<missing?1:-1)*(x===0?y:3);
}
function signatures(a,b,c){
 if(a>b)[a,b]=[b,a];if(b>c)[b,c]=[c,b];if(a>b)[a,b]=[b,a];
 let k=N*(N*a+b)+c;if(cache[k])return cache[k];
 let out=[];
 for(const p of marks){let s=0,h=1,j=0;
  for(;j<4;j++){let a0=diff(p[0],DS[a][j]),b0=diff(p[1],DS[b][j]),c0=diff(p[2],DS[c][j]);let z=desc[9*a0+3*b0+c0];if(z===99)break;s+=h*z;h*=7}
  if(j===4&&!out.includes(s))out.push(s)
 }
 return cache[k]=out;
}
const DIFF=DS.map((a)=>{
 const lab=[0,...a], v=[];
 for(let i=0;i<4;i++)for(let j=i+1;j<5;j++)v.push(diff(lab[j],lab[i]));
 return v;
});
const OFF=1200;
let hit = null;
function lit(xs,mask,target){
 const ids=[];
 for(let i=0;i<xs.length;i++)if((mask>>i)&1)ids.push(i);
 if(ids.length!==3)throw Error("three positions expected");
 for(const w of marks){
  let z=0,m=1,j=0;
  for(;j<4;j++){
   let [a,b,c]=ids.map((i,h)=>diff(w[h],DS[xs[i]][j]));
   let h=desc[9*a+3*b+c];if(h===99)break;z+=m*h;m*=7;
  }
  if(j===4&&z===target)return ids.map((i,h)=>[i,w[h]]);
 }
 throw Error("missing literal witness");
}
function audit(xs,m,s,other){
 let out=lit(xs,m,s);if(other)out.push(...lit(xs,other,-s));
 if (new Set(out.map(t=>t[0])).size!==out.length)throw Error("intersection");
 for(let j=-1;j<4;j++){
  let h=[0,0,0];for(let [i,c] of out) h[j<0?c:diff(c,DS[xs[i]][j])]++;
  if(h.some(k=>k!==out.length/3))throw Error("unbalanced certificate");
 }
 return out;
}
function checkAdd(xs,saved,x){
 let n=xs.length,add=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  let m=(1<<i)|(1<<j)|(1<<n);
  for(let r of signatures(xs[i],xs[j],x)){
   if(r===0){hit=[m,0,0];return null;}
   let opposite=saved[OFF-r];
   let other=opposite?.find(v=>(v&m)===0);if(other){hit=[m,r,other];return null;}
   add.push([OFF+r,m]);
  }
 }
 return add;
}
function check(xs){
 const cur=[],saved=[];
 for(let x of xs){let a=checkAdd(cur,saved,x);if(a===null)return audit([...cur,x],...hit);
  for(let [r,m] of a)(saved[r]??=[]).push(m);cur.push(x);
 }
 return null;
}


const D=JSON.parse(require("node:fs").readFileSync(process.argv[2], "utf8"));
const mod=x=>(x+99)%3, T=DS.map(v=>[0,...v]), types=T.map((_,x)=>x);
const E=[];for(let i=0;i<4;i++)for(let j=i+1;j<5;j++)E.push([i,j]);
const edge=(i,j)=>E.findIndex(([a,b])=>a===Math.min(i,j)&&b===Math.max(i,j));
const code=x=>x[1]+3*x[2]+9*x[3]+27*x[4];
const margins=[[11,9,9],[10,11,8],[10,8,11],[9,10,10]];
const pack=h=>h[0]+12*h[1]+144*h[2],pack2=(a,b)=>1728*a+b;
const tables=new Map();
function comps(n){let a=[];for(let i=0;i<=n;i++)for(let j=0;j<=n-i;j++)a.push([i,j,n-i-j]);return a;}
function allowed(A,B,G){
 const k=A.join()+":"+B.join()+":"+G.join();
 if(tables.has(k))return tables.get(k);
 let r=new Set();
 for(let a of comps(A[0]))for(let b of comps(A[1])){
  let c=B.map((n,i)=>n-a[i]-b[i]);if(c.some(x=>x<0))continue;
  let m=[a,b,c],d=[0,0,0];
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)d[mod(j-i)]+=m[i][j];
  if(d.every((x,i)=>x===G[i]))r.add(pack2(pack(a),pack(m.map(v=>v[0]))));
 }
 tables.set(k,r);return r;
}
const perms=[];
function fill(v){if(v.length===5){perms.push(v);return;}for(let i=0;i<5;i++)if(!v.includes(i))fill([...v,i])}
fill([]);
const auto=perms.flatMap(p=>[1,2].map(s=>({
 p,s,edges:E.map(([a,b])=>edge(p[a],p[b])),
 signs:E.map(([a,b])=>mod(s*(p[a]<p[b]?1:2)))
})));
function phase(P,cap=2500,proposalCap=12000){
 const acts=E.map((_,i)=>i).filter(e=>P[e]!==3), target=E.map((_,e)=>margins[P[e]]), flat=target.flat();
 const orbit=auto.filter(({edges,signs})=>edges.every((k,i)=>P[i]===(P[k]===3?3:mod(signs[i]*P[k]))));
 const first=acts.reduce((a,b)=>orbit.filter(g=>g.edges[a]===a).length>=orbit.filter(g=>g.edges[b]===b).length?a:b);
 const L=E.map(([u,v],e)=>P[e]===3?[]:types.filter(x=>mod(T[x][v]-T[x][u])===P[e]));
 const X=E.map((_,e)=>E.map(([u,v],f)=>L[e].filter(x=>mod(T[x][v]-T[x][u])===P[f])));
 for(let e of acts)for(let f of acts)if(X[e][f].length!==(e===f?27:9))throw Error("affine rank");
 const leftovers=types.filter(x=>acts.every(e=>!L[e].includes(x)));
 const directions=E.map(([a,b],e)=>E.map(([c,d],f)=>{
  if(e===f||P[e]===3||P[f]===3)return null;
  const o=[a,b].find(v=>v===c||v===d);
  if(o===undefined)return null;
  let u=o===a?b:a,v=o===c?d:c,g=edge(u,v);
  let A=mod((a===o?1:2)*P[e]), B=mod((c===o?1:2)*P[f]);
  const rev=(p,h,s)=>[0,1,2].map(k=>target[p][mod((s?1:2)*(k+h))]);
  // x_u-x_o=h_e^out+U, x_v-x_o=h_f^out+V.
  const tab=allowed(rev(e,A,a===o),rev(f,B,c===o),rev(g,B-A,u<v));
  return {o,u,v,B,tab};
 }));
 const domains=E.map(([u,v],e)=>{
  if(P[e]===3)return null;
  const keep=[0,1,2,3,4].filter(x=>x!==v);
  const grid=Array.from({length:27},(_,x)=>{
   let y=[0,0,0,0,0];keep.forEach((i,k)=>{if(k)y[i]=DS[x][k-1]});
   y[v]=mod(y[u]+P[e]);return code(y);
  });
  let states=[], seen=new Set();
  for(let p=0;p<D.length;p++)for(let t=0;t<27;t++){
   let [vs,m]=D[p],cnt=new Uint8Array(81);
   for(let i=0;i<vs.length;i++){
    let x=vs[i],y=DS[t].slice(0,3).reduce((q,c,k)=>q+3**k*mod(c+DS[x][k]),0);
    cnt[grid[y]]=m[i];
   }
   let key=grid.reduce((q,x,j)=>q+3**j*cnt[x],0);
   if(seen.has(key))continue;seen.add(key);
   let k=X[e].map((a,f)=>f===e?-1:a.reduce((q,x,j)=>q+cnt[x]*3**j,0));
   let h=directions[e].map(d=>{
    if(!d)return -1;
    const a=[0,0,0];
    for(let x of L[e])a[mod(T[x][d.v]-T[x][d.o]-d.B)]+=cnt[x];
    return pack(a);
   });
   states.push({p,t,cnt,k,h});
  }
  return states;
 });
 const maps=orbit.filter(g=>g.edges[first]===first).map(({p,s})=>L[first].map(x=>{
  let y=p.map(i=>T[x][i]);return code(y.map(v=>mod(s*(v-y[0]))));
 }));
 const reps=new Map();
 for(let x of domains[first]){
  const v=Math.min(...maps.map(m=>m.reduce((q,k,j)=>q+x.cnt[k]*3**j,0)));
  if(!reps.has(v))reps.set(v,x);
 }
 function compatible(x,e,y,f){
  return x.k[f]===y.k[e]&&(!directions[e][f]||directions[e][f].tab.has(pack2(x.h[f],y.h[e])));
 }
 const stats={P,first,uncovered:leftovers.length,reps:reps.size,autos:maps.length,stabilizer:orbit.length,cap,proposalCap,
   nodes:Array(acts.length+1).fill(0),proposals:0,overlap:0,overflow:0,neutral:0,term:0,capped:false,examples:[],completions:[]};
 function attempt(){
  if(stats.capped||stats.proposals===proposalCap){stats.capped=true;return false;}
  stats.proposals++;return true;
 }
 function walk(depth,d,c){
  if(stats.capped||stats.nodes.reduce((a,b)=>a+b,0)===cap){stats.capped=true;return;}
  stats.nodes[depth]++;
  let xs=[], m=Array(30).fill(0);
  for(let x=0;x<81;x++)for(let i=0;i<c[x];i++){
   xs.push(x);DIFF[x].forEach((v,e)=>m[3*e+v]++);
  }
  if(xs.length>29||m.some((x,i)=>x>flat[i])){stats.overflow++;return;}
  if(depth>=2){
   let w=check(xs);
   if(w){
    stats.neutral++;
    if(stats.examples.length<2)stats.examples.push(w.map(([i,c])=>[xs[i],c]));
    return;
   }
  }
  if(depth===acts.length){
   stats.term++;if(stats.completions.length<2)stats.completions.push({xs,leftovers,remaining:flat.map((x,i)=>x-m[i])});
   return;
  }
  let k=-1;for(let e of acts)if(d[e]&&(k<0||d[e].length<d[k].length))k=e;
  for(let x of d[k]){
   if(!attempt())return;
   let q=d.map((ds,e)=>e===k?null:ds?.filter(y=>compatible(x,k,y,e)));
   if(q.some(a=>a&&a.length===0)){stats.overlap++;continue;}
   let v=c.slice();for(let j of L[k])v[j]=x.cnt[j];walk(depth+1,q,v);
  }
 }
 // Index the first selection by its necessary exact overlap key.  Buckets
 // preserve input order; the full compatibility predicate is still checked.
 const buckets=domains.map((a,f)=>{
  if(f===first||!a)return null;
  const bucket=new Map();
  for(let x of a){let k=x.k[first];if(!bucket.has(k))bucket.set(k,[]);bucket.get(k).push(x);}
  return bucket;
 });
 // Audit the indexed filter against literal whole-domain filtering on its
 // first representative, on every phase and every other edge.
 let pilot=true;
 for(let x of reps.values()){
  if(!attempt())break;
  let d=buckets.map((a,f)=>a&&(a.get(x.k[f])??[]).filter(y=>compatible(x,first,y,f)));
  if(pilot){
   for(let f of acts)if(f!==first){
    let t=domains[f].filter(y=>compatible(x,first,y,f));
    if(t.length!==d[f].length||t.some((z,i)=>z!==d[f][i]))throw Error("index audit");
   }
   pilot=false;
  }
  if(d.some(a=>a&&a.length===0)){stats.overlap++;continue;}
  walk(1,d,x.cnt);
 }
 return stats;
}

const seen=new Uint8Array(4**10), count=Array.from({length:3},()=>Array(11).fill(0)),
 raw=count.map(r=>r.slice()), subset=[];
function choose(n,k){
 if(k<0||k>n)return 0;
 let c=1;for(let i=1;i<=k;i++)c=c*(n-i+1)/i;
 return c;
}
for(let k=0;k<seen.length;k++){
 if(seen[k])continue;
 let q=Array.from({length:10},(_,i)=>(k>>(2*i))&3), L=q.filter(t=>t===3).length, B=q.filter(t=>t===1||t===2).length;
 if(L>2)continue;
 let v=new Set();
 for(let {edges,signs} of auto){
  let x=edges.reduce((s,e,i)=>s|((q[e]===3?3:mod(signs[i]*q[e]))<<(2*i)),0);
  seen[x]=1;v.add(x);
 }
 count[L][B]++;raw[L][B]+=v.size;
 if(L===1&&B===4)subset.push(q);
}
for(let l=0;l<3;l++)for(let b=0;b<=10;b++){
 if(raw[l][b]!==choose(10,l)*choose(10-l,b)*2**b)throw Error("multinomial coverage");
}

const lo=Number(process.argv[3]??0),hi=Number(process.argv[4]??100);
if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo<0||hi<lo||hi>100)throw Error("invalid exact range");
const report=subset.slice(lo,hi).map(x=>phase(x,2500,12000));
if(raw[1][4]!==20160||count[1][4]!==100||subset.length!==100||report.length!==hi-lo)
  throw Error("one-light-four-skew orbit coverage");
const unresolved=report.filter(r=>r.capped||r.term>0).map(r=>({P:r.P,capped:r.capped,term:r.term}));
function independentTable(A,B,G){
 const s=new Set();
 for(let r of comps(A[0]))for(let c of comps(B[0])){
  if(c[0]!==r[0])continue;
  for(let e=0;e<=Math.min(A[1]-c[1],B[1]-r[1]);e++){
   let f=A[1]-c[1]-e,h=B[1]-r[1]-e,i=A[2]-c[2]-h;
   if(i<0||i!==B[2]-r[2]-f)continue;
   if(r[0]+e+i!==G[0]||r[1]+f+c[2]!==G[1]||r[2]+c[1]+h!==G[2])continue;
   s.add(1728*pack(r)+pack(c));
  }
 }
 return s;
}
for(let [k,v] of tables){
 let [a,b,g]=k.split(":").map(s=>s.split(",").map(Number)), w=independentTable(a,b,g);
 if(v.size!==w.size||[...v].some(x=>!w.has(x)))throw Error("independent table audit");
}
console.log(JSON.stringify({range:[lo,hi],count,raw,tableCount:tables.size,tableKeys:[...tables.keys()].sort(),unresolved,report}));
