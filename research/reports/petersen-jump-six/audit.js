"use strict";

// Usage: node audit.js [raw-certificate.json]
// The sibling transfer.js is byte-identical to the source in PR #222 at 44c0f66.
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");

function audited(k,l,L){
 const r=k+1, summary=[], cache=new Map(), total=[];
 function trans(key) {if(!cache.has(key))cache.set(key,next(unkey(key),k).map(statekey));return cache.get(key);}
 let oldN=0,exactN=0,missN=0,extN=0,coverN=0;
 for(let mask=0;mask<1<<r;mask++){
  const seed=statekey(start(k,mask,0));
  const old=new Set;
  for(let sw=0;sw<1<<l;sw++){
    const C=[];let valid=true;
    for(let j=0;j<l;j++){
       const at=j?C[j-1]&1:mask&1, it=j>=k?(C[j-k]>>1&1):(mask>>(j+1)&1), s=sw>>j&1;
       const b=2-at-s,y=2-it-s;
       if(b>1||b<0||y>1||y<0){valid=false;break;}
       C.push(b+2*y+4*s);
    }
    if(valid){const m=literalStrip(k,l,mask,C);if(m)old.add(statekey(m));}
  }
  if(!old.size)continue;
  let layers=[new Map([[seed,null]])];
  for(let j=1;j<=L;j++){
    const B=new Map;
    for(const a of layers[j-1].keys())for(const b of trans(a))if(!B.has(b))B.set(b,a);
    layers.push(B);
    if(j===l&&(old.size!==B.size||[...B.keys()].some(z=>!old.has(z))))throw Error("independent short audit");
  }
  const end=layers[L], selected=new Set, losses=[];
  for(const a of old){
    oldN++;
    if(end.has(a)){selected.add(a);exactN++;continue;}
    missN++;
    const M=unkey(a), active=M.map((v,i)=>v>=0?i:-1).filter(i=>i>=0), pairs=active.filter(i=>M[i]>i).map(i=>[i,M[i]]);
    const row=[...end.keys()].filter(key=>unkey(key).every((v,i)=>(v>=0)===(M[i]>=0))).map(key=>[key,unkey(key)]);
    const E=Array(2*r+2).fill(-1), winners=[];let exterior=0,miss=null;
    const match=(u,v)=>{E[u]=v;E[v]=u;};
    const check=(last,used)=>{
      if(used===(1<<pairs.length)-1){
        match(last,2*r+1);
        if(!independentOutOK(M,E))throw Error("bad generated exterior");
        exterior++; extN++;
        let found=winners.find(([,a])=>pathOK(a,E));
        if(!found){found=row.find(([,a])=>pathOK(a,E));if(found)winners.push(found);}
        if(!found){miss=E.slice();return;}
        if(!independentOutOK(found[1],E))throw Error("independent literal gluing failure");
        E[last]=E[2*r+1]=-1; return;
      }
      for(let i=0;i<pairs.length&&!miss;i++)if(!(used>>i&1))for(const p of [0,1]){
         const [u,v]=pairs[i],enter=p?u:v,exit=p?v:u;
         match(last,enter); check(exit,used|1<<i);E[last]=E[enter]=-1;
         if(miss)break;
      }
    };
    check(2*r,0);
    if(miss)return {ok:false,mask,active,exterior,miss,old:M,row:row.length,oldN,extN,loss:losses};
    for(const [x] of winners)selected.add(x);
    losses.push({M,exterior,row:row.length,winners:winners.map(([x])=>unkey(x))});
    summary.push({mask,active:active.length,exterior,row:row.length,winners:winners.length});
  }
  const covers=[];
  for(const z of selected){
    let a=z, c=[];
    for(let j=L;j>0;j--){
      const p=layers[j].get(a);
      const aa=+(p.charCodeAt(0)>0),bb=+(a.charCodeAt(0)>0),dd=+(a.charCodeAt(k)>0);
      c.push(bb+2*dd+4*(2-aa-bb));a=p;
    }
    c.reverse();
    const actual=literalStrip(k,L,mask,c);
    if(!actual||statekey(actual)!==z)throw Error("literal long audit");
    coverN++;covers.push([unkey(z),c.join("")]);
  }
  total.push({mask,covers,losses});
 }
 return {ok:true,k,l,L,oldN,exactN,missN,extN,coverN,summary,total};
}

function independentExteriorReplay(data) {
  let all = 0;
  let compatible = 0;
  for (const {losses} of data.total) {
    for (const {M, winners} of losses) {
      const used = M.map((v, i) => v >= 0 ? i : -1).filter(i => i >= 0);
      for (const exterior of pm([...used, 14, 15], Array(16).fill(-1))) {
        all++;
        if (!independentOutOK(M, exterior)) continue;
        compatible++;
        if (!winners.some(winner => independentOutOK(winner, exterior))) {
          throw Error("exterior gluing failed");
        }
      }
    }
  }
  return {all, compatible};
}

function independentBaseReplay(base, through) {
  const found = new Set();
  for (const [n, q, firstLayer, lastLayer, word] of base.result) {
    const a = firstLayer;
    const b = 2*q + lastLayer;
    const key = [n, q, firstLayer, lastLayer].join(",");
    if (a === b || word.length !== n || /[^0-7]/.test(word) || found.has(key)) throw Error("base orbit");
    found.add(key);
    const graph = Array.from({length: 2*n}, () => []);
    const add = (u,v) => { graph[u].push(v); graph[v].push(u); };
    for (let j = 0; j < n; j++) {
      const bits = +word[j];
      if (bits & 1) add(2*j, 2*((j+1)%n));
      if (bits & 2) add(2*j+1, 2*((j+6)%n)+1);
      if (bits & 4) add(2*j, 2*j+1);
    }
    if (!graph.every((adj, v) => adj.length === (v === a || v === b ? 1 : 2))) {
      throw Error("degree in literal base path");
    }
    const seen = new Set([a]), todo = [a];
    for (let i = 0; i < todo.length; i++) {
      for (const v of graph[todo[i]]) if (!seen.has(v)) {
        seen.add(v);
        todo.push(v);
      }
    }
    if (seen.size !== 2*n) throw Error("disconnected literal base path");
  }
  let wanted = 0;
  for (let n = 13; n <= through; n++) {
    for (let q = 0; 2*q <= n; q++) {
      for (const [a, b] of [[0,0],[0,1],[1,1]]) {
        if (q === 0 && a === b) continue;
        const expected = !(n === 18 && a === 0 && b === 0 && q % 2 === 0);
        if (expected !== found.has([n,q,a,b].join(","))) throw Error("missing base orbit");
        if (expected) wanted++;
      }
    }
  }
  return wanted;
}

const source = fs.readFileSync(path.join(__dirname, "transfer.js"), "utf8").split("function elevenControl()")[0];
const oldParity = "if(n%2===0&&((q+fv-fu)&1)===0)";
if (!source.includes(oldParity)) throw Error("read transfer.js in PR #222 at 44c0f66");
const core = source.replace(oldParity, "if(k%2===1&&n%2===0&&((q+fv-fu)&1)===0)");
const execute = new Function(core + "\n" + [audited, independentExteriorReplay, independentBaseReplay].map(f => f.toString()).join("\n") + `
  const strip = audited(6, 6, 48);
  if (!strip.ok) throw Error("missing strip expansion");
  const exterior = independentExteriorReplay(strip);
  const base = solveBase(6, 13, 96, true);
  const paths = independentBaseReplay(base, 96);
  return {strip, exterior, base, paths};
`);
const {strip, exterior, base, paths} = execute();
const {total, ...stripSummary} = strip;
const digest = x => createHash("sha256").update(JSON.stringify(x)).digest("hex");
console.log(JSON.stringify({
  strip: stripSummary, exterior, paths, exceptions: base.unresolved,
  stripSHA256: digest(strip.total), baseSHA256: digest(base.result)
}, null, 2));
if (process.argv[2]) fs.writeFileSync(process.argv[2], JSON.stringify({strip, base}) + "\n");
