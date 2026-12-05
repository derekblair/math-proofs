"use strict";

// Usage: node petersen-seven-audit.js transfer.js petersen-six-audit.js [certificate.json]
// Use transfer.js from math-proofs PR #222 at commit 44c0f66 and the saved jump-six audit.
const fs = require("node:fs");

function auditPaths(data,jump,first,last){
 const seen=new Set();
 for(const [n,q,a,b,word] of data.result){
   if(n<first||n>last)continue;
   const s=a,t=2*q+b;
   const edges=Array.from({length:2*n},()=>[]);
   function add(v,w){edges[v].push(w);edges[w].push(v);}
   if(word.length!==n) throw Error("word length");
   for(let i=0;i<n;i++){
     const bits=+word[i];
     if(bits&1)add(2*i,2*((i+1)%n));
     if(bits&2)add(2*i+1,2*((i+jump)%n)+1);
     if(bits&4)add(2*i,2*i+1);
   }
   const key=[n,q,a,b].join(",");
   if(s===t||seen.has(key))throw Error("bad key");
   seen.add(key);
   if(!edges.every((E,v)=>E.length===(v===s||v===t?1:2)))throw Error("bad degree");
   const found=new Set([s]),stack=[s];
   while(stack.length)for(const v of edges[stack.pop()])if(!found.has(v)){found.add(v);stack.push(v);}
   if(found.size!==2*n)throw Error("not connected");
 }
 let expected=0;
 for(let n=first;n<=last;n++)for(let q=0;2*q<=n;q++)for(const [a,b] of [[0,0],[0,1],[1,1]]){
   if(q===0&&a===b)continue;
   if(jump%2&&n%2===0&&(q+a+b)%2===0)continue;
   expected++;
   if(!seen.has([n,q,a,b].join(",")))throw Error("unwitnessed orbit");
 }
 if(expected!==seen.size)throw Error("unexpected orbit");
 return expected;
}

const matchBasis=new Map([[2,[[1,0]]]]);
function getBasis(t){
 if(matchBasis.has(t))return matchBasis.get(t);
 const prev=getBasis(t-2), out=[];
 for(const a of prev){
   const x=a[t-3];
   const swap=a.concat(x,t-3);swap[x]=t-2;swap[t-3]=t-1;
   out.push(swap,a.concat(t-1,t-2));
 }
 matchBasis.set(t,out);return out;
}
function makesCycle(a,b){
 let v=0;
 for(let j=0;j<a.length/2;j++){
   v=b[a[v]];
   if(v===0)return 2*j+2===a.length;
 }
 return false;
}
function project(a){
 let bits=0n;
 for(const b of getBasis(a.length))bits=(bits<<1n)|BigInt(makesCycle(a,b));
 return bits;
}
function restrictMatching(M,active){
 const ix=new Map(active.map((u,i)=>[u,i]));
 return active.map(u=>ix.get(M[u]));
}
function spanningSubset(old,rows){
 const basis=new Map(), t=getBasis(old.length).length;
 function reduce(x){
   let combination=0n;
   for(let i=t-1;i>=0;i--)if((x>>BigInt(i))&1n){
      if(!basis.has(i))return {x,i,combination};
      const entry=basis.get(i);x^=entry[0];combination^=entry[1];
   }
   return {x,combination};
 }
 for(let j=0;j<rows.length;j++){
   const v=reduce(project(rows[j]));
   if(v.x)basis.set(v.i,[v.x,v.combination^(1n<<BigInt(j))]);
 }
 const z=reduce(project(old));
 if(z.x)return null;
 return rows.map((_,i)=>i).filter(i=>(z.combination>>BigInt(i))&1n);
}

function auditClosed(data){
 const width=2*(data.k+1), rowStats=[];
 let all=0, connected=0, covers=0, rankPass=0;
 for(const {mask,losses,covers:words} of data.total){
  for(const [matching,word] of words){
   const check=literalStrip(data.k,data.L,mask,word.split("").map(Number));
   if(!check||statekey(check)!==statekey(matching))throw Error("invalid rebuilt strip");
   covers++;
  }
  for(const {M,winners} of losses){
   const active=M.map((v,i)=>v>=0?i:-1).filter(i=>i>=0), ports=active.map((_,i)=>i);
   const old=restrictMatching(M,active);
   const rows=winners.map(w=>restrictMatching(w,active));
   let accepted=0;
   for(const E of pm(ports,Array(active.length).fill(-1))){
     all++;
     if(!makesCycle(old,E))continue;
     accepted++;connected++;
     if(!rows.some(q=>makesCycle(q,E)))throw Error("missing closed exterior");
   }
   const subset=spanningSubset(old,rows);
   if(subset)rankPass++;
   rowStats.push({mask,ports:active.length,accepted,original:winners.length,rankSubset:subset?.length??null});
  }
 }
 return {all,connected,covers,rankPass,rowStats};
}

const [transferPath, sixAuditPath, outputPath] = process.argv.slice(2);
if (!transferPath || !sixAuditPath) throw Error("provide both source paths");
const transfer = fs.readFileSync(transferPath, "utf8").split("function elevenControl()")[0];
if (!transfer.includes("if(n%2===0&&((q+fv-fu)&1)===0)")) {
  throw Error("expected the original jump-five transfer with odd-jump parity filter");
}
const six = fs.readFileSync(sixAuditPath, "utf8");
const start = six.indexOf("function audited(");
const end = six.indexOf("function independentExteriorReplay(");
if (start < 0 || end <= start) throw Error("unexpected jump-six audit source");
const kernel = six.slice(start, end).replace(
  "const seed=statekey(start(k,mask,0));",
  "cache.clear(); const seed=statekey(start(k,mask,0));"
);
const source = [
  transfer,
  kernel,
  getBasis,
  makesCycle,
  project,
  restrictMatching,
  spanningSubset,
  auditClosed,
  auditPaths,
  "const matchBasis = new Map([[2, [[1,0]]]]);",
  `const base = solveBase(7, 15, 126, true);
   const paths = auditPaths(base, 7, 15, 126);
   const strip = audited(7, 7, 63);
   if (!strip.ok) throw Error("missing strip expansion");
   const closed = auditClosed(strip);
   return {base, paths, strip, closed};`
].join("\n");
const {base, paths, strip, closed} = new Function(source)();
const {all, connected, covers, rankPass} = closed;
console.log({paths, short:strip.oldN, exact:strip.exactN, changed:strip.missN,
             admissibleExteriors:strip.extN, longCovers:strip.coverN, all, connected, covers, rankPass});
if (outputPath) fs.writeFileSync(outputPath, JSON.stringify({base, strip})+"\n");