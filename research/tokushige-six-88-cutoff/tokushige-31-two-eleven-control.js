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

const D=JSON.parse(require("node:fs").readFileSync(process.argv[2], "utf8"));
function fill(ts,cs,q,l){
 return ts.flatMap((t,i)=>{
  let y=DS[t].slice(0,3).reduce((a,d,j)=>a+3**j*((d+DS[q][j])%3),0)+27*l;
  return Array(cs[i]).fill(y)
 });
}
const pmax=[[9,11,11],[11,9,11],[11,11,9],[10,10,11],[10,11,10],[11,10,10]];
function margin(xs){
 let P=Array.from({length:10},()=>[0,0,0]);for(let x of xs)DIFF[x].forEach((y,i)=>P[i][y]++);
 return P.every(M=>pmax.some(T=>M.every((x,j)=>x<=T[j])));
}

const permutations=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
function canonical([v,c]){
 let best;
 for(let t of v)for(let p of permutations){
  let n=Array(27).fill(0);
  v.forEach((x,i)=>{let z=p.reduce((a,j,k)=>a+3**k*diff(DS[x][j],DS[t][j]),0);n[z]=c[i]});
  let r=n.join("");if(best===undefined||r<best)best=r;
 }
 return best;
}
const reps=new Map();
for(let a=0;a<D.length;a++){let r=canonical(D[a]);if(!reps.has(r))reps.set(r,a);}
let R=Array.from(reps.values()), c=0, marginOK=0, survived=0, short=0,six=0, maxPrefix=0, prefixCounts={}, examples={};
for(let a of R){
 let sa=fill(...D[a],0,1);
 if(check(sa)!==null)throw Error("bad 11-template");
 for(let b=0;b<D.length;b++)for(let t=0;t<27;t++){
  c++;let xs=sa.concat(fill(...D[b],t,2));
  if(margin(xs))marginOK++;
  const z=check(xs);
  if(!z){survived++;continue;}
  if(z.length===3)short++;else if(z.length===6)six++;else throw Error("wrong witness size");
  let pre=Math.max(...z.map(x=>x[0]))+1;
  maxPrefix=Math.max(maxPrefix,pre);
  prefixCounts[pre]=(prefixCounts[pre]||0)+1;
  examples[z.length]??={a,b,t,z};
 }
}
const out={R,c,marginOK,survived,short,six,maxPrefix,prefixCounts,examples};
if(c!==38880||marginOK!==30720||survived!==0||short!==0||six!==38880||maxPrefix!==18)
  throw Error("replay mismatch: "+JSON.stringify(out));
console.log(JSON.stringify(out));