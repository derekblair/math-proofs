#!/usr/bin/env node
'use strict';
// Usage: node tokushige-30-singleton-control.js <length11-atlas.json>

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
  for(let e=0;e<4;e++)for(let f=0;f<4;f++)if(e!==f){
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

const D=JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8")), dom=E.slice(0,4).map((_,e)=>domain(e,D));
const L=Array.from({length:4},(_,i)=>universe.filter(v=>inFiber(v,i)));
for(let e=0;e<4;e++)for(let x of dom[e]){
 x.hist=L[e].reduce((a,v)=>{
    for(let j=0;j<4;j++)a[3*j+T[v][j+1]]+=x.cnt[v];
    return a;
 },Array(12).fill(0));
}
const perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
function k0(v){
 let a;
 for(let p of perm){
  let key=Array(27).fill(0);
  for(let j=0;j<27;j++){
    let h=local(j),k=p.reduce((u,x,i)=>u+3**i*h[x],0);
    key[k]=v.cnt[3*j];
  }
  let k=key.join("");if(a===undefined||k<a)a=k;
 }
 return a;
}
function compatible(x,e,y,f){
 if(x.projection[f]!==y.projection[e])return false;
 for(let k=0;k<3;k++)if(x.hist[3*f+k]!==y.hist[3*e+k])return false;
 return true;
}
const rep=new Map();for(let x of dom[0]){let k=k0(x);if(!rep.has(k))rep.set(k,x);}
const stats={reps:rep.size,nodes:0,capped:false,cap:4500,overlapDead:0,neutral:0,margin:0,term:0,residualTests:0,residualNeutral:0,solution:0,byDepth:[0,0,0,0,0],depthNeutral:[0,0,0,0,0],best:null};
const pop=x=>x.toString(2).replace(/0/g,"").length;
const bitTypes=Array.from({length:16},(_,m)=>DS[0].reduce((r,_,j)=>r+3**j*(1+((m>>j)&1)),0));
const high=bitTypes.map((_,i)=>i).filter(i=>pop(i)>=3),low=bitTypes.map((_,i)=>i).filter(i=>pop(i)<=2).sort((a,b)=>pop(b)-pop(a));
function expand(c){let xs=[];for(let i=0;i<81;i++)for(let j=0;j<c[i];j++)xs.push(i);return xs;}
const target=E.map(([i,j])=>i===0?[11,10,9]:[10,10,10]).flat();
function extend(xs,M){
 const totals=[];let z=4;
 for(let i=0;i<4;i++)totals[1<<i]=9-M[3*i+2];
 for(let i=0;i<3;i++)for(let j=i+1;j<4;j++){
  let r=totals[1<<j]-(10-M[3*z+1]),s=totals[1<<i]-(10-M[3*z+2]);z++;
  if(r!==s)return;
  totals[(1<<i)|(1<<j)]=r;
 }
 totals[0]=30-xs.length;
 if(totals.some(v=>v<0))return;
 const c=Array(16).fill(0);
 function go(i){
  if(i<high.length){for(let q=0;q<=2;q++){c[high[i]]=q;go(i+1);}return;}
  stats.residualTests++;
  for(let m of low){
    let k=totals[m];
    for(let q=0;q<16;q++)if(q!==m&&(q&m)===m)k-=c[q];
    if(k<0||k>2)return;
    c[m]=k;
  }
  let tail=[];c.forEach((m,i)=>{for(let j=0;j<m;j++)tail.push(bitTypes[i])});
  let all=xs.concat(tail);
  if(all.length!==30)throw Error("residue length");
  let counts=Array(30).fill(0);for(let x of all)DIFF[x].forEach((v,i)=>counts[3*i+v]++);
  if(!counts.every((v,i)=>v===target[i]))throw Error("residue margin");
  if(check(all)!==null){stats.residualNeutral++;return;}
  stats.solution++;stats.best??=all;
 }
 go(0);
}
function dfs(p,d,c){
 if(stats.nodes>=stats.cap){stats.capped=true;return;}
 stats.nodes++;stats.byDepth[p]++;
 const xs=expand(c), M=Array(30).fill(0);
 for(let x of xs)DIFF[x].forEach((v,i)=>M[3*i+v]++);
 if(xs.length>30||M.some((v,i)=>v>target[i])){stats.margin++;return;}
 if(p>=2&&check(xs)!==null){stats.neutral++;stats.depthNeutral[p]++;return;}
 if(p===4){stats.term++;extend(xs,M);return;}
 let e=-1;
 for(let f=0;f<4;f++)if(d[f]&&(e<0||d[f].length<d[e].length))e=f;
 for(let x of d[e]){
  if(stats.capped)return;
  let dd=d.slice();dd[e]=null;
  for(let f=0;f<4;f++)if(dd[f])dd[f]=dd[f].filter(y=>compatible(x,e,y,f));
  if(dd.some(a=>a&&a.length===0)){stats.overlapDead++;continue;}
  let cc=c.slice();for(let v of L[e])cc[v]=x.cnt[v];
  dfs(p+1,dd,cc);
 }
}
for(let x of rep.values()){
 let d=dom.map((d,e)=>e===0?null:d.filter(y=>compatible(x,0,y,e)));
 if(d.some(a=>a&&a.length===0)){stats.overlapDead++;continue;}
 dfs(1,d,x.cnt.slice());
 if(stats.capped)break;
}
if(stats.reps!==396||stats.nodes!==604||stats.capped||stats.term!==0||
   stats.overlapDead!==832||stats.neutral!==142||stats.margin!==66||
   stats.solution!==0)throw Error("replay mismatch: "+JSON.stringify(stats));
console.log(JSON.stringify(stats));
