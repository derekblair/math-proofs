#!/usr/bin/env node
'use strict';
// Usage: node tokushige-30-two-two-one-control.js <length11-atlas.json>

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
const ee=[];for(let i=0;i<4;i++)for(let j=i+1;j<5;j++)ee.push([i,j]);
const perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const pack=(h)=>h[0]+12*h[1]+144*h[2], pack2=(a,b)=>a*1728+b, M=[11,10,9];
function compositions(n){
 let out=[];for(let i=0;i<=n;i++)for(let j=0;j<=n-i;j++)out.push([i,j,n-i-j]);return out;
}
let allow=Array.from({length:4},()=>new Set()), tableCount=[0,0,0,0];
for(let a of compositions(11))for(let b of compositions(10)){
 const c=M.map((h,j)=>h-a[j]-b[j]);if(c.some(h=>h<0))continue;
 const v=[a,b,c], d=[0,0,0], e=[0,0,0];
 for(let i=0;i<3;i++)for(let j=0;j<3;j++){d[mod(j-i)]+=v[i][j];e[mod(i+j)]+=v[i][j];}
 let k=pack2(pack(a),pack(v.map(x=>x[0])));
 if(d.every(h=>h===10)){allow[0].add(k);tableCount[0]++;}
 for(let f=0;f<3;f++)if(e.every((h,i)=>h===M[mod(-f-i)])){allow[1+f].add(k);tableCount[1+f]++;}
}
const E=[[0,2],[0,3],[1,2],[1,3],[2,4],[3,4],[4,0],[4,1]], first=4;
const code=x=>x[1]+3*x[2]+9*x[3]+27*x[4];
function phase(H,cap){
 const P=[...H,0,0,0,0], size=E.length;
 const delta=(x,e)=>mod(T[x][E[e][1]]-T[x][E[e][0]]-P[e]);
 const L=E.map((_,e)=>types.filter(x=>delta(x,e)===0));
 const L2=E.map((_,e)=>E.map((_,f)=>L[e].filter(x=>delta(x,f)===0)));
 if(!L2.every((row,e)=>row.every((r,f)=>r.length===(e===f?27:9))))throw Error("rank");
 const leftovers=types.length-new Set(L.flat()).size;
 const mode=E.map(([u,v],e)=>E.map(([x,y],f)=>{
  if(e===f)return -1;
  if(u===x||v===y)return 0;
  if(v!==x&&u!==y)return -1;
  let b=v===x?y:v,a=v===x?u:x;
  let g=E.findIndex(([i,j])=>i===b&&j===a);
  if(g<0)throw Error("missing triangle");
  return 1+mod(P[e]+P[f]+P[g]);
 }));
 const key=(l,c)=>l.reduce((z,x,j)=>z+3**j*c[x],0);
 const domains=E.map(([u,v],e)=>{
  const drop=v===0?u:v,keep=[0,1,2,3,4].filter(x=>x!==drop);
  const grid=Array.from({length:27},(_,x)=>{
   let y=[0,0,0,0,0];
   keep.forEach((i,k)=>{if(k)y[i]=DS[x][k-1]});
   y[drop]=v===drop?mod(y[u]+P[e]):mod(y[v]-P[e]);return code(y);
  });
  let dedup=new Set(), d=[];
  for(let p=0;p<D.length;p++)for(let t=0;t<27;t++){
   let [a,b]=D[p], cnt=new Uint8Array(81);
   a.forEach((x,i)=>{let y=DS[t].slice(0,3).reduce((s,v,k)=>s+3**k*mod(v+DS[x][k]),0);cnt[grid[y]]=b[i]});
   let z=key(grid,cnt);if(dedup.has(z))continue;dedup.add(z);
   let keys=L2[e].map((r,f)=>e===f?-1:key(r,cnt));
   let hist=mode[e].map((m,f)=>{
    if(m<0)return -1;
    let h=[0,0,0];for(let x of L[e])h[delta(x,f)]+=cnt[x];
    return pack(h);
   });
   d.push({p,t,cnt,keys,hist});
  }
  return d;
 });
 const normal=(H[0]===H[2]&&H[1]===H[3]?[[0,1],[1,0]]:[[0,1]]).map(p=>L[first].map(x=>{
  let y=[T[x][p[0]],T[x][p[1]],T[x][2],T[x][3],T[x][4]];
  return code(y.map(v=>mod(v-y[0])));
 }));
 const orbits=new Map();
 for(let x of domains[first]){
  const q=Math.min(...normal.map(r=>key(r,x.cnt)));
  if(!orbits.has(q))orbits.set(q,x);
 }
 const target=Array(30).fill(10);
 E.forEach(([u,v],e)=>{
  let i=ee.findIndex(([a,b])=>a===Math.min(u,v)&&b===Math.max(u,v));
  for(let r=0;r<3;r++)target[3*i+mod((u<v?1:-1)*(r+P[e]))]=M[r];
 });
 function compat(x,e,y,f){
  return x.keys[f]===y.keys[e]&&(mode[e][f]<0||allow[mode[e][f]].has(pack2(x.hist[f],y.hist[e])));
 }
 let stats={H,leftovers,domain:domains.map(x=>x.length),symmetry:normal.length,reps:orbits.size,cap,
 nodes:Array(size+1).fill(0),neutral:0,neutralBySize:[0,0],overlap:0,margin:0,term:0,capped:false,examples:[]};
 function walk(p,d,c){
  if(stats.capped||stats.nodes.reduce((a,b)=>a+b,0)===cap){stats.capped=true;return;}
  stats.nodes[p]++;
  let xs=[],m=Array(30).fill(0);
  for(let x=0;x<81;x++)for(let j=0;j<c[x];j++){xs.push(x);DIFF[x].forEach((r,i)=>m[3*i+r]++);}
  if(xs.length>30||m.some((r,i)=>r>target[i])){stats.margin++;return;}
  if(p>=2){
   let w=check(xs);
   if(w){
    stats.neutral++;stats.neutralBySize[w.length===3?0:1]++;
    if(stats.examples.length<1)stats.examples.push(w.map(([i,c])=>[xs[i],c]));
    return;
   }
  }
  if(p===size){stats.term++;return;}
  let i=-1;
  for(let e=0;e<size;e++)if(d[e]&&(i<0||d[e].length<d[i].length))i=e;
  for(let x of d[i]){
   if(stats.capped)return;
   let y=d.map((a,f)=>f===i?null:a?.filter(z=>compat(x,i,z,f)));
   if(y.some(a=>a&&a.length===0)){stats.overlap++;continue;}
   let v=c.slice();for(let x0 of L[i])v[x0]=x.cnt[x0];
   walk(p+1,y,v);
  }
 }
 for(let x of orbits.values()){
  if(stats.capped)break;
  let y=domains.map((a,f)=>f===first?null:a.filter(z=>compat(x,first,z,f)));
  if(y.some(a=>a&&a.length===0)){stats.overlap++;continue;}
  walk(1,y,x.cnt);
 }
 return stats;
}

const O=new Map();
for(let i=0;i<81;i++){
 const h=[Math.floor(i/27),Math.floor(i/9)%3,Math.floor(i/3)%3,i%3];
 let orbit=[];
 for(let u=0;u<2;u++)for(let v=0;v<2;v++)for(let t=0;t<2;t++){
  orbit.push([0,1,2,3].map(k=>{
   let a=(k>>1)^u,b=(k&1)^v;
   return t?h[2*b+a]:h[2*a+b];
  }).join(""));
 }
 let k=orbit.sort()[0];O.set(k,1+(O.get(k)??0));
}
if(O.size!==21||Array.from(O.values()).reduce((r,s)=>r+s,0)!==81)throw Error("phase coverage");
const report=Array.from(O.keys()).sort().map(k=>phase(k.split("").map(Number),3000));
const expected=[[650,1864,24,2],[1137,3484,9,6],[1136,3485,14,0],[1140,3272,11,7],[1134,3292,10,2],[194,2213,0,0],[1122,3317,0,0],[1126,3321,2,2],[1125,3345,3,0],[194,2214,0,0],[194,2201,0,0],[194,2217,0,0],[194,2217,0,0],[194,2201,0,0],[194,2214,0,0],[628,1724,9,1],[1123,3205,0,1],[194,2193,0,0],[194,2180,0,0],[194,2194,0,0],[36,1082,2,0]];
if(JSON.stringify(tableCount)!=="[55,55,45,55]")throw Error("table replay");
for(let i=0;i<report.length;i++){
 const r=report[i];
 const z=[r.nodes.reduce((a,b)=>a+b,0),r.overlap,r.neutral,r.margin];
 if(JSON.stringify(z)!==JSON.stringify(expected[i])||r.capped||r.term!==0||r.neutralBySize[0]!==0)
  throw Error("Unexpected proof replay: "+JSON.stringify(r));
 let binary=0;
 for(let j=0;j<16;j++){
  let x=[0,1,2,3].map(k=>1+((j>>k)&1));
  if(r.H.every((h,k)=>mod(x[2+(k&1)]-x[k>>1])!==h))binary++;
 }
 if(binary!==r.leftovers)throw Error("complement count");
}
if(Math.max(...report.map(r=>r.leftovers))!==7)throw Error("complement maximum");
console.log(JSON.stringify({tables:tableCount,report}));
