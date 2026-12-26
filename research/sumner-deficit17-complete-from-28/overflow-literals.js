// node sumner-deficit17-order28-overflow-literals.js literal63.js cap12-width7.json cap13-width7.json
"use strict";
const fs = require("node:fs");
const [solverFile, r12File, r13File] = process.argv.slice(2);
const ending = '\nconst fs=require("fs");';
const {createHash}=require("node:crypto");
const sourceBytes=fs.readFileSync(solverFile);
if(createHash("sha256").update(sourceBytes).digest("hex")!=="2d0911e1da0c8560643d225848e1e3e042676deea085e6cade0e7ecb0c263399")throw Error("Unexpected archive SHA");
const source=sourceBytes.toString("utf8");
if (!source.includes(ending)) throw Error("Wrong pinned literal solver");
const adaptive = new Function(source.split(ending)[0] + "\nreturn adaptive;")();
function parse(key) {
  const A = [];
  let at = 0;
  function visit(p, d) {
    if (key[at++] !== "(") throw Error("Wrong opening token");
    const v = A.length;
    A.push([]);
    if (p >= 0) {
      A[p].push([v, d]);
      A[v].push([p, -d]);
    }
    while (key[at] === "+" || key[at] === "-") visit(v, key[at++] === "+" ? 1 : -1);
    if (key[at++] !== ")") throw Error("Wrong closing token");
  }
  visit(-1, 0);
  if (at !== key.length) throw Error("Wrong terminal offset");
  return A;
}

function rooted(A, p, sign, prev=-1){
 return "("+A[p].filter(([v])=>v!==prev).map(([v,s])=>(s*sign===1?"+":"-")+rooted(A,v,sign,p)).sort().join("")+")";
}
function residues(caseRows){
 const out=new Set();
 for(const row of caseRows){
  const n=row.edges.length+1, A=Array.from({length:n},()=>[]);
  row.edges.forEach(([u,v],i)=>{const d=(row.mask>>i)&1?1:-1;A[u].push([v,d]);A[v].push([u,-d]);});
  for(let r=0;r<n;r++)for(const d of [1,-1])out.add(rooted(A,r,d));
 }
 return [...out];
}
function pureStars(b){
 const res=[];
 for(const sign of ["+","-"]){
  res.push("("+Array(b-1).fill(sign+"()").join("")+")");
  res.push("("+(sign==="+"?"-":"+")+"("+Array(b-2).fill(sign+"()").join("")+"))");
 }
 return res;
}
function target(B,i,extra){
 let b="("+["-"+B,...(extra==="+"||extra==="-"?[extra+"()"]:[])].sort().join("")+")";
 for(let k=1;k<i;k++)b="(+"+b+")";
 return "("+["+"+b,"+()",...(extra==="p"?["+()"]:[]),...Array(11).fill("-()")].sort().join("")+")";
}
function edgeWords(r12,r13){
 const W=new Map();
 const data={12:[...pureStars(12),...residues(r12)],13:[...pureStars(13),...residues(r13)],14:pureStars(14)};
 for(const [b,i] of [[14,1],[13,2],[12,3],[13,1]]){
  for(const B of data[b])for(const extra of b+i===15?[""]:["p","+","-"]){
   const word=target(B,i,extra);
   if(W.has(word))continue;
   W.set(word,b+":"+i);
  }
 }
 return W;
}
function verifyOverflow(input,max=7){
 const M=adaptive.modelSets(max), H=Array.from({length:max-2},(_,i)=>i+3);
 const rows=edgeWords(input[12],input[13]), meta={}, open=[];
 for(const [key,shape] of rows){
  const A=parse(key), r=adaptive.task({A,key},M,H,53);
  if(A.length!==28||A[0].filter(([v,s])=>s===-1&&A[v].length===1).length!==11)throw Error("Invalid normalized word");
  const box=meta[shape]??={total:0,checks:0,widths:{}};
  box.total++;
  if(!r.h){open.push({A,key,shape});continue;}
  box.checks+=r.checked;box.widths[r.h]=(box.widths[r.h]||0)+1;
 }
 return {words:rows.size,rooted:{12:residues(input[12]).length,13:residues(input[13]).length},meta,open};
}

const input = Object.fromEntries([[12, r12File], [13, r13File]].map(([b, file]) => {
  const report = JSON.parse(fs.readFileSync(file, "utf8"));
  if (report.unresolved.some(r => r.edges.length !== b - 1)) throw Error("Wrong branch residue size");
  return [b, report.unresolved];
}));
const report = verifyOverflow(input);
console.log(JSON.stringify(report));
if (report.open.length) process.exitCode = 1;
