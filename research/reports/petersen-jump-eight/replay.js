"use strict";

// Usage: node replay.js [optional-certificate.json]
// Replays all finite base witnesses and the 8-to-80 expansion.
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
 if((n===24&&a===0&&b===0&&q%2===0)||(n===17&&((q===0&&a===0&&b===1)||([1,4,7].includes(q)&&a===0&&b===0)||(q===8&&a===1&&b===1))))continue;
   if(jump%2&&n%2===0&&(q+a+b)%2===0)continue;
   expected++;
   if(!seen.has([n,q,a,b].join(",")))throw Error("unwitnessed orbit");
 }
 if(expected!==seen.size)throw Error("unexpected orbit");
 return expected;
}

const path=require("node:path");
const [outputPath]=process.argv.slice(2);
const sourceFile=x=>fs.readFileSync(path.join(__dirname,x),"utf8");
let transfer = sourceFile("transfer-pinned.js").split("function pumpWitnesses")[0];
const parity = "if(n%2===0&&((q+fv-fu)&1)===0)";
if (!transfer.includes(parity)) throw Error("read transfer.js at 44c0f66");
transfer = transfer.replace(parity, "if(k%2===1&&n%2===0&&((q+fv-fu)&1)===0)")
  .replace("tasks.push({n,q,fu,fv});", `
    if (k===8&&((n===24&&fu===0&&fv===0&&q%2===0)||
        (n===17&&((q===0&&fu===0&&fv===1)||
        ([1,4,7].includes(q)&&fu===0&&fv===0)||(q===8&&fu===1&&fv===1))))) continue;
    tasks.push({n,q,fu,fv});
  `);
const rank=sourceFile("basis.js");
const sample=sourceFile("sampler.js");
const chunks=sourceFile("blocks.js");
const source = [transfer, rank, sample, chunks, auditPaths.toString(), `
  const base=solveBase(8,17,160,true);
  const paths=auditPaths(base,8,17,160);
  const data=samplePump(8,8,80,2048);
  const sampled=resolve(data);
  for(const group of data.rows){
    const c=group.cases[0];
    group.arr=c.using ? c.using.map(i=>group.arr[i]) : [];
    if(c.using)c.using=group.arr.map((_,i)=>i);
  }
  const stats=[];
  const index=new Map(data.rows.map(group=>[512*group.left+group.right,group]));
  for(let left=0;left<512;left+=32){
    const {words,...batch}=exactChunks(data,8,10,left,left+32);
    if(batch.failed)throw Error(JSON.stringify(batch.fail));
    for(const w of words){
      const group=index.get(512*w.left+w.right);
      group.arr=w.words;
      group.cases[0].using=w.words.map((_,i)=>i);
      group.cases[0].by=w.how;
    }
    stats.push(batch);
  }
  const check=verifyEightProof(data);
  if(check.missing)throw Error("incomplete expansion certificate");
  for(const group of data.rows){
    group.arr=group.cases[0].using.map(i=>group.arr[i]);
    group.cases[0].using=group.arr.map((_,i)=>i);
  }
  return {base, data, paths, sampled, stats, check};
`].join("\n");
const {base,data,paths,sampled,stats,check} = new Function(source)();
const hash=(x)=>require("node:crypto").createHash("sha256").update(JSON.stringify(x)).digest("hex");
const stripDigest=hash(data.rows),baseDigest=hash(base.result);
if(paths!==19141||data.rows.length!==3653||check.direct!==966||check.rank!==2684||check.closed!==3||
   check.missing||check.coverWords!==30229||
   stripDigest!=="a8e8c126c061af6e2d0cf9f1e256d897362c8e225c6f71510390f0a32f6c1d2c"||
   baseDigest!=="cd978a771ed3d499f8ecef395155d782421e00c9fa62d534295121a76367d1ad") throw Error("certificate changed");
console.log({paths, signatures:data.rows.length,check,stripDigest,baseDigest});
if (outputPath) fs.writeFileSync(outputPath, JSON.stringify({base,data})+"\n");