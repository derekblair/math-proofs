"use strict";
const A=require("node:assert/strict");
const pow=(r,g)=>(r+1)**g;
const cost=(r,g)=>(((g-1)*r-1)*pow(r,g-1)+2-g);
function states(r,g){
 let X=[[]];for(let j=0;j<g;j++)X=X.flatMap(q=>Array.from({length:r+1},(_,a)=>[...q,a]));
 return X.slice(0,-1);
}
function scope(x,r){let s=0n;for(let a=0;a<x.length;a++)for(let j=x[a];j<r;j++)s|=1n<<BigInt(a*r+j);return s;}
let st=731934;
const rng=n=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return st%n;};
function roots(v){const p=Array.from({length:v},(_,i)=>i);
 const f=i=>p[i]===i?i:(p[i]=f(p[i]));
 return [f,(a,b)=>{a=f(a);b=f(b);if(a===b)return false;p[a]=b;return true;}];
}
let graphs=0, edges=0, betas=0;
for(const [r,g] of [[1,2],[2,2],[3,2],[1,3],[2,3],[1,4]])for(let rep=0;rep<39;rep++){
 const X=states(r,g), C=X.map(x=>scope(x,r)), base=X.length;
 const map=new Map(X.map((x,i)=>[x.join(","),i])), H=[];
 for(let i=0;i<base;i++)for(let a=0;a<g;a++){
  const y=X[i].slice();y[a]++;
  const j=map.get(y.join(","));if(j!==undefined)H.push([i,j]);
 }
 const E=[], witnesses=[];
 for(const [v,w] of H){
  const path=[v];
  for(let j=0,L=rng(4);j<L;j++){path.push(C.length);C.push(C[v]);}
  for(let j=0,R=rng(4);j<R;j++){path.push(C.length);C.push(C[w]);}
  path.push(w);witnesses.push(path);
  for(let j=1;j<path.length;j++)E.push([path[j-1],path[j]]);
 }
 for(let k=0;k<g;k++){const a=rng(base);C.push(C[a]&~(1n<<BigInt(rng(g*r))));}
 function already(a,b){
  const todo=[a],seen=new Set();
  while(todo.length){
   const x=todo.pop();if(x===b)return true;if(seen.has(x))continue;seen.add(x);
   for(const [y,z] of E)if(y===x)todo.push(z);
  }
  return false;
 }
 for(let k=0;k<base;k++){
  let a=rng(C.length),b=rng(C.length);
  if(a!==b&&(C[b]&~C[a])===0n&&!already(b,a))E.push([a,b]);
 }
 for(const [i,j] of E)A.ok(!already(j,i));
 A.equal(H.length, g*r*pow(r,g-1)-g);
 const [fiber,join]=roots(C.length);
 for(const path of witnesses)for(let j=1;j<path.length;j++)
  if(C[path[j-1]]===C[path[j]])join(path[j-1],path[j]);
 const induced=new Set(),labels=new Set(X.map((_,i)=>fiber(i)));
 A.equal(labels.size,base);
 for(const path of witnesses){
  const p=path.map(fiber).filter((j,i,q)=>i===0||q[i-1]!==j);
  A.equal(p.length,2);A.ok(labels.has(p[0])&&labels.has(p[1]));
  induced.add(p.join(","));
 }
 A.equal(induced.size,H.length);A.equal(H.length-base+1,cost(r,g));
 const [rt,add]=roots(C.length);
 let wraps=0;
 for(const [i,j] of E){A.equal(C[j]&~C[i],0n);if(!add(i,j))wraps++;}
 const beta= E.length-C.length+new Set(C.map((_,i)=>rt(i))).size;
 A.equal(wraps,beta);A.ok(beta>=cost(r,g));
 edges+=E.length;betas+=beta;graphs++;
}
let partitions=0;
function all(t,b,pre=[]){
 if(b===1)return [[...pre,t]];
 let out=[];for(let i=1;i<=t-b+1;i++)out.push(...all(t-i,b-1,[...pre,i]));return out;
}
for(let r=1;r<=5;r++)for(let s=1;s<=10;s++)for(let b=1;b<=s;b++){
 const q=Math.floor(s/b),t=s%b;
 const expect=(b-t)*cost(r,q)+t*cost(r,q+1);
 let min=Infinity;for(const L of all(s,b)){min=Math.min(min,L.reduce((h,g)=>h+cost(r,g),0));partitions++;}
 A.equal(min,expect);
}
const pop=x=>x.toString(2).split("1").length-1;
const masks=Array.from({length:4096},(_,i)=>4095-i).filter(x=>pop(x)===6).slice(0,512);
const hasWitness=S=>Array.from({length:12},(_,i)=>i).every(i=>!(S>>i&1)||masks.some(x=>(x&S)===1<<i));
const seen=[0,0,0,0];
for(let s=1;s<4096;s++)if(pop(s)<=3&&hasWitness(s))seen[pop(s)]++;
A.deepEqual(seen,[0,12,66,193]);
const layouts=[Array.from({length:12},(_,i)=>[i]),Array.from({length:6},(_,i)=>[2*i,2*i+1]),
 [[6,7,11],[8,9,10],[4,5],[2,3],[0,1]],[[6,7,11],[8,9,10],[3,4,5],[0,1,2]]];
for(const L of layouts){
 A.equal(new Set(L.flat()).size,12);for(const P of L)A.ok(hasWitness(P.reduce((x,i)=>x|1<<i,0)));
}
A.deepEqual(layouts.map(L=>L.reduce((z,g)=>z+cost(31,g.length)*32,0)),[0,184320,4089792,7995264]);
console.log("PASS: "+graphs+" expanded DAGs; "+edges+" monotone edges; "+betas+" total cycle rank; extracted grid minors");
console.log("PASS: "+partitions+" exhaustive block compositions; balanced Pareto verified");
console.log("PASS: fixture witnesses 12 singles / 66 pairs / 193 triples; graph bytes 0 / 184320 / 4089792 / 7995264");
