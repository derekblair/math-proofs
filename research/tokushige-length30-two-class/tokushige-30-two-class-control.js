#!/usr/bin/env node
'use strict';
// Usage: node tokushige-30-two-class-control.js <length11-atlas.json>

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
function phase(H,cap=6000,capResidual=1000){
 const actual=Array.from({length:81},(_,x)=>[0,...DS[x]]);
 const E=[[0,2],[0,3],[0,4],[1,2],[1,3],[1,4]];
 const P=[0,0,0,...H];
 const mod=x=>(x+9)%3;
 const diffAt=(x,e)=>mod(actual[x][E[e][1]]-actual[x][E[e][0]]-P[e]);
 const L=E.map((_,e)=>actual.map((_,x)=>x).filter(x=>diffAt(x,e)===0));
 const K=E.map((_,e)=>E.map((_,f)=>L[e].filter(x=>diffAt(x,f)===0)));
 if(!K.every((r,e)=>r.every((v,f)=>v.length===(e===f?27:9))))throw Error("affine rank");
 const leftover=actual.map((_,i)=>i).filter(x=>E.every((_,e)=>diffAt(x,e)!==0));
 const star=E.map(([i,j],e)=>E.map(([u,v],f)=>e!==f&&(i===u||j===v)));
 const key=(l,c)=>l.reduce((r,x,j)=>r+(3**j)*c[x],0);
 function dom(e){
  const [u,v]=E[e], keep=[0,1,2,3,4].filter(x=>x!==v), types=Array.from({length:27},(_,i)=>{
   const h=[0,0,0,0,0];
   keep.forEach((q,j)=>{if(j)h[q]=DS[i][j-1]});
   h[v]=mod(h[u]+P[e]);
   return h[1]+3*h[2]+9*h[3]+27*h[4];
  });
  let count=new Set(), ret=[];
  for(let i=0;i<D.length;i++)for(let t=0;t<27;t++){
   let [vs,m]=D[i], c=new Uint8Array(81);
   vs.forEach((x,j)=>{let v=DS[x].slice(0,3).reduce((r,h,k)=>r+3**k*mod(h+DS[t][k]),0);c[types[v]]=m[j]});
   let z=key(types,c);if(count.has(z))continue;count.add(z);
   let k=K[e].map((l,f)=>f===e ? -1 : key(l,c)), hist=E.map((_,f)=>{
    if(!star[e][f])return 0;
    let h=[0,0,0];for(let x of L[e])h[diffAt(x,f)]+=c[x];
    return h[0]+12*h[1]+144*h[2];
   });
   ret.push({i,t,c,k,hist});
  }
  return ret;
 }
 let d=E.map((_,i)=>dom(i));
 function compat(x,e,y,f){
  return x.k[f]===y.k[e]&&(!star[e][f]||x.hist[f]===y.hist[e]);
 }
 const symmetricPairs=[[0,1],[0,2],[1,2]].filter(([a,b])=>H[a]===H[b]);
 // Fix an A=0 fiber invariant under a nontrivial leaf swap when possible.
 let first=0,pair=symmetricPairs[0];
 if(pair)first=[0,1,2].find(x=>!pair.includes(x));
 let map=actual.map((x,i)=>{
  if(!pair)return i;
  const y=x.slice(), [a,b]=pair.map(u=>u+2);
  [y[a],y[b]]=[y[b],y[a]];
  return y[1]+3*y[2]+9*y[3]+27*y[4];
 });
 let reps=new Map(), target=Array(30).fill(10);
 const EE=[];for(let i=0;i<4;i++)for(let j=i+1;j<5;j++)EE.push([i,j]);
 for(let k=0;k<6;k++){
  let e=EE.findIndex(([u,v])=>u===E[k][0]&&v===E[k][1]);
  target[3*e+P[k]]=11;target[3*e+mod(P[k]+2)]=9;
 }
 const testM=(c)=>{
  let xs=[], m=Array(30).fill(0);
  for(let x=0;x<81;x++)for(let j=0;j<c[x];j++){
   xs.push(x);DIFF[x].forEach((v,i)=>m[3*i+v]++);
  }
  return [xs,m];
 };
 for(let x of d[first]){
  let a=key(L[first],x.c),b=key(L[first].map(x=>map[x]),x.c);
  let k=Math.min(a,b);if(!reps.has(k))reps.set(k,x);
 }
 const stats={H,first,domain:d.map(x=>x.length),leftover:leftover.length,reps:reps.size,cap,capResidual,capped:false,
   node:[0,0,0,0,0,0,0],margin:0,neutral:0,neutralBySize:[0,0],overlap:0,term:0,residual:0,survivors:0,examples:[]};
 function finish(xs,m){
  let a=leftover.slice(), r=target.map((x,i)=>x-m[i]);
  let can=Array.from({length:a.length+1},()=>new Int8Array(30));
  for(let i=a.length-1;i>=0;i--){can[i].set(can[i+1]);DIFF[a[i]].forEach((v,j)=>can[i][3*j+v]+=2);}
  function go(i,tail){
   if(stats.residual===capResidual){stats.capped=true;return;}
   stats.residual++;
   if(r.some((x,k)=>x<0||x>can[i][k]))return;
   if(i===a.length){
    if(xs.length+tail.length!==30)throw Error("length30");
    if(check(xs.concat(tail))===null)stats.survivors++;
    return;
   }
   for(let c=0;c<=2;c++){
    if(stats.capped)break;
    go(i+1,tail.concat(Array(c).fill(a[i])));
    DIFF[a[i]].forEach((v,j)=>r[3*j+v]--);
   }
   // Restore exactly, even if cap stops this walk.
   DIFF[a[i]].forEach((v,j)=>r[3*j+v]=target[3*j+v]-m[3*j+v]-tail.reduce((s,x)=>s+(DIFF[x][j]===v),0));
  }
  go(0,[]);
 }
 function dfs(p,d,c){
  if(stats.capped||stats.node.reduce((a,b)=>a+b,0)===cap){stats.capped=true;return;}
  stats.node[p]++;
  let [xs,m]=testM(c);
  if(xs.length>30||m.some((v,k)=>v>target[k])){stats.margin++;return;}
  if(p>=2){
   let w=check(xs);
   if(w){
    stats.neutral++;stats.neutralBySize[w.length===3?0:1]++;
    if(stats.examples.length<3)stats.examples.push(w.map(([i,h])=>[xs[i],h]));
    return;
   }
  }
  if(p===6){stats.term++;finish(xs,m);return;}
  let e=-1;
  for(let i=0;i<6;i++)if(d[i]&&(e<0||d[i].length<d[e].length))e=i;
  for(let x of d[e]){
   if(stats.capped)return;
   let next=d.map((ds,f)=>f===e?null:ds?.filter(y=>compat(x,e,y,f)));
   if(next.some(ds=>ds&&ds.length===0)){stats.overlap++;continue;}
   let y=c.slice();for(let z of L[e])y[z]=x.c[z];
   dfs(p+1,next,y);
  }
 }
 for(let x of reps.values()){
  if(stats.capped)break;
  let z=d.map((a,f)=>f===first?null:a.filter(y=>compat(x,first,y,f)));
  if(z.some(a=>a&&a.length===0)){stats.overlap++;continue;}
  dfs(1,z,x.c);
 }
 return stats;
}

const orbit=[[0,0,0],[0,0,1],[0,1,2]];
const report=orbit.map(H=>phase(H,6000,1000));
const checks=[[10,1044,704,17,61,1812],[7,1044,632,2,12,1942],[6,1944,1130,2,6,3556]];
for(let i=0;i<3;i++){
 const r=report[i], z=[r.leftover,r.reps,r.node.reduce((a,b)=>a+b,0),r.margin,r.neutral,r.overlap];
 if(JSON.stringify(z)!==JSON.stringify(checks[i])||r.capped||r.term!==0||r.survivors!==0||r.neutralBySize[0]!==0)
  throw Error("Unexpected proof replay: "+JSON.stringify(r));
}
console.log(JSON.stringify(report));
