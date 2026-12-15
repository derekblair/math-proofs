
"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const E=(a,b)=>a<b?a+","+b:b+","+a;
const nbase=9,ts0=[[6,2,0],[1,4,7],[8,3,5]],g0=[6,4,3];
function fixture(q){const n=nbase*q,V=Array.from({length:n},(_,i)=>i),mod=x=>(x+n)%n;
const ts=Array.from({length:q},(_,j)=>ts0.map(t=>t.map(x=>x+9*j))).flat(),
g=Array.from({length:q},(_,j)=>g0.map(x=>x+9*j)).flat(), A=ts.map(t=>t[0]), has=x=>A.includes(x),
id=V.map(x=>ts.findIndex(t=>t.includes(x))),boundary=x=>has(mod(x-1))||has(mod(x+1));
const red=V.map(x=>E(x,mod(x+1))),aux=new Set(red),forced=V.filter(x=>!has(x)&&!has(mod(x+1))).map(x=>red[x]),
forbid=new Set(),mixedRepair=new Map(),tag=new Map();
for(const [j,t] of ts.entries()){
 const a=t[0],b=g[j],f=t.filter(x=>x!==b);forbid.add(E(n+f[0],n+f[1]));
 const live=t.slice(1).filter(boundary);assert(a===b||live.length<=1,"ineligible");
 for(const x of live){const e=E(a,x);assert(!aux.has(e),"coincides with rim");aux.add(e);tag.set(e,j);if(a!==b&&x!==b)mixedRepair.set(e,b)}
}
for(const x of V.filter(x=>!has(x)&&boundary(x)))assert(aux.has(E(ts[id[x]][0],x)),"boundary not covered");
function lift(p){let used=new Set(p.map((a,i)=>E(a,p[(i+1)%n])));assert(forced.every(e=>used.has(e)),"forced");
 const J=[],omit=new Set(),spacer=new Map();
 for(let i=0;i<n;i++){
  const a=p[i],b=p[mod(i+1)],pr=p[mod(i-1)],t=tag.get(E(a,b)),s=tag.get(E(pr,a));
  if(has(a)&&t!==undefined&&s!==undefined){assert(t===s,"nonlocal");omit.add(a)}else J.push(a);
  if(t!==undefined&&!(has(b)&&tag.has(E(b,p[mod(i+2)]))))J.push(n+t);
  if(mixedRepair.has(E(a,b)))spacer.set(n+t,mixedRepair.get(E(a,b)));
 }
 for(const a of omit){assert(!spacer.has(n+id[a]),"two spacers");spacer.set(n+id[a],a)}
 const C=J.map((x,i)=>E(x,J[(i+1)%J.length])),ids=new Map();
 for(const x of V){ids.set(E(x,mod(x+1)),x);ids.set(E(x,n+id[x]),n+x)}
 const adj=new Set();
 for(const [e, i] of ids)for(const [f,j] of ids)if(i<j&&e.split(",").some(x=>f.split(",").includes(x)))adj.add(E(i,j));
 const assign=new Map(J.map(x=>[x,[]]));
 for(const [e,i] of ids)if(!C.includes(e)){
   let [x,y]=e.split(",").map(Number);const c=y>=n?y:undefined;
   const a=c!==undefined&&spacer.get(c)===x?c:assign.has(x)?x:y;
   assert(assign.has(a),"inactive");assign.get(a).push(i);
 }
 const walk=[];
 for(let i=0;i<J.length;i++)walk.push(...assign.get(J[i]),ids.get(C[i]));
 assert(walk.length===2*n&&new Set(walk).size===2*n,"roster");
 for(let i=0;i<walk.length;i++){
  const e=E(walk[i],walk[(i+1)%walk.length]);assert(adj.has(e)&&!forbid.has(e),"edge");
 }
 return {J,walk,repairs:spacer.size,forbiddenMixed:[...mixedRepair.keys()].filter(e=>used.has(e))};
}
function oldSafeSearch(){let count=0;const s=[];function rec(i){if(i<ts.length){for(const x of [-1,...ts[i]]){s[i]=x;rec(i+1)}return}
 const B=s.filter(x=>x>=0);if(!B.length||B.some(x=>B.includes(mod(x+1))))return;
 for(const x of B)for(const y of [mod(x-1),mod(x+1)]){
  const j=id[y];if(s[j]<0||(s[j]!==g[j]&&y!==g[j]))return;
 }count++}rec(0);return count}
const result={n,A,forbiddenMixed:0,lifts:0};
if(q===1){const p=[0];function dfs(){if(p.length===n){if(p[1]>p.at(-1)||!aux.has(E(p[0],p.at(-1))))return;
const used=new Set(p.map((x,i)=>E(x,p[(i+1)%n])));if(!forced.every(e=>used.has(e)))return;
if(red.every(e=>used.has(e)))return;const l=lift(p);result.lifts++;if(l.forbiddenMixed.length){result.forbiddenMixed++;result.witness={p:[...p],...l}}return}
for(const x of V)if(!p.includes(x)&&aux.has(E(p.at(-1),x))){p.push(x);dfs();p.pop()}}
dfs();assert(result.lifts>0&&result.forbiddenMixed>0,"proper fixture");}
if(q<=3){result.oldSafe=oldSafeSearch();if(q===1)assert(!result.oldSafe,"old safe criterion unexpectedly fits");}
return result;
}
console.log(Array.from({length:5},(_,i)=>fixture(i+1)));