#!/usr/bin/env node
'use strict';
// Pass tokushige-91-four-row-length11-profiles.json as argv[2].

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


const E=[];
for(let u=0;u<4;u++)for(let v=u+1;v<5;v++)E.push([u,v]);
const T=Array.from({length:81},(_,k)=>[0,k%3,(k/3|0)%3,(k/9|0)%3,k/27|0]);
const POW=Array.from({length:9},(_,i)=>3**i);
const local=k=>[k%3,(k/3|0)%3,k/9|0];
const code=t=>t[1]+3*t[2]+9*t[3]+27*t[4];
const inFiber=(x,e)=>T[x][E[e][0]]===T[x][E[e][1]];
const universe=T.map((_,i)=>i);
const overlaps=E.map((_,e)=>E.map((_,f)=>universe.filter(x=>inFiber(x,e)&&inFiber(x,f))));
if(!overlaps.every((row,e)=>row.every((a,f)=>a.length===(e===f?27:9))))throw Error("projection ranks");
if(!universe.every(x=>E.some((_,e)=>inFiber(x,e))))throw Error("uncovered");
function domain(e,profiles){
 let [u,v]=E[e], R=[0,1,2,3,4].filter(x=>x!==v);
 let map=Array.from({length:27},(_,i)=>{
  let xs=[0,0,0,0,0],d=local(i);
  R.forEach((x,k)=>{if(k)xs[x]=d[k-1]});
  xs[v]=xs[u];return code(xs)
 });
 let seen=new Set(),raw=[];
 for(let p=0;p<profiles.length;p++)for(let j=0;j<27;j++){
 let [v,w]=profiles[p],d=local(j),cnt=new Uint8Array(81);
 v.forEach((k,i)=>{
  let a=local(k),y=(a[0]+d[0])%3+3*((a[1]+d[1])%3)+9*((a[2]+d[2])%3);
  cnt[map[y]]=w[i];
 });
 let key=map.map(x=>cnt[x]).join("");if(seen.has(key))continue;seen.add(key);
 let projection=overlaps[e].map((a,f)=>e===f?-1:a.reduce((r,x,i)=>r+POW[i]*cnt[x],0));
 raw.push({p,j,cnt,projection});
 }
 return raw;
}
function ac(domains,report){
 const d=domains.slice();
 let rounds=[],work=0;
 for(let cycle=0;;cycle++){
  let changed=false;
  for(let e=0;e<10;e++)for(let f=0;f<10;f++)if(e!==f){
   work++;
   let allowed=new Set(d[f].map(x=>x.projection[e]));
   let z=d[e].filter(x=>allowed.has(x.projection[f]));
   if(z.length!==d[e].length){changed=true;d[e]=z;}
   if(z.length===0){if(report)report.push({cycle,sizes:d.map(a=>a.length),work});return null;}
  }
  if(report)report.push({cycle,sizes:d.map(a=>a.length),work});
  if(!changed)return d;
 }
}

const domains=E.map((_,e)=>domain(e,JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8")))), report=[], first=ac(domains,report);
let stats={nodes:0,arcReject:0,boundsReject:0,terminals:0,neutralReject:0,witnesses:0,cap:1500,capped:false,depth:0}, best=null,completions=[];
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
function key0(x){
 let best=null;
 for(let p of perms)for(let s of [1,2]){
  let a=Array(27).fill(0);
  for(let j=0;j<27;j++){
   let d=local(j), k=p.reduce((a,u,v)=>a+3**v*((s*d[u])%3),0);
   a[k]=x.cnt[3*j];
  }
  let k=a.join("");if(best===null||k<best)best=k;
 }
 return best;
}
const inc=universe.map(x=>E.map((_,e)=>e).filter(e=>inFiber(x,e)));
const profile=(out)=>{
 let xs=[];
 for(let x=0;x<81;x++)for(let j=0;j<out[x];j++)xs.push(x);
 return xs;
};
function bounds(d){
 let L=new Uint8Array(81), U=new Uint8Array(81).fill(2);
 for(let e=0;e<10;e++){
  let lo=new Uint8Array(81).fill(2),hi=new Uint8Array(81);
  for(let v of d[e])for(let x of overlaps[e][e]){
   let c=v.cnt[x];if(c<lo[x])lo[x]=c;if(c>hi[x])hi[x]=c;
  }
  for(let x of overlaps[e][e]){
   if(lo[x]>L[x])L[x]=lo[x];if(hi[x]<U[x])U[x]=hi[x];
  }
 }
 let a=0,b=0,LM=new Uint16Array(30),UM=new Uint16Array(30);
 for(let x=0;x<81;x++){
  let l=L[x],u=U[x];if(l>u)return false;
  a+=l;b+=u;
  DIFF[x].forEach((v,i)=>{LM[3*i+v]+=l;UM[3*i+v]+=u});
 }
 if(a>31||b<31)return false;
 return LM.every((v,i)=>v<=(i%3===0?11:10)&&UM[i]>=(i%3===0?11:10));
}
function solve(c,g){
 if(stats.nodes>=stats.cap){stats.capped=true;return;}
 stats.nodes++;stats.depth=Math.max(stats.depth,g);
 let d=ac(c);
 if(d===null){stats.arcReject++;return;}
 if(!bounds(d)){stats.boundsReject++;return;}
 let m=-1;
 for(let e=0;e<10;e++)if(d[e].length>1&&(m<0||d[e].length<d[m].length))m=e;
 if(m<0){
  stats.terminals++;let out=new Uint8Array(81);
  for(let x of universe){
   out[x]=d[inc[x][0]][0].cnt[x];
   if(!inc[x].every(e=>d[e][0].cnt[x]===out[x]))throw Error("inconsistent");
  }
  let xs=profile(out);if(xs.length!==31)throw Error("length inconsistent");
  const witness=check(xs);
  completions.push({support:Array.from(out.entries()).filter(x=>x[1]!==0),
    assignments:d.map(a=>[a[0].p,a[0].j]),witness,
    witnessTypes:witness?.map(([i,c])=>[xs[i],c])});
  if(witness){stats.neutralReject++;return;}
  stats.witnesses++;best=best||xs;return;
 }
 for(let q of d[m]){
  if(stats.capped)return;
  let dd=d.slice();dd[m]=[q];solve(dd,g+1);
 }
}
let reps=new Map();
if(first)for(let x of first[0]){let r=key0(x);if(!reps.has(r))reps.set(r,x);}
if(first)for(let x of reps.values()){
 let d=first.slice();d[0]=[x];solve(d,1);
 if(stats.capped)break;
}
const result={size:domains.map(x=>x.length),arc:report,reps:reps.size,stats,best,completions};
if(stats.nodes!==102 || stats.arcReject!==99 || stats.terminals!==2 ||
    stats.neutralReject!==2 || stats.witnesses!==0 || stats.capped ||
    reps.size!==100)throw Error("replay mismatch: "+JSON.stringify(result));
console.log(JSON.stringify(result));
