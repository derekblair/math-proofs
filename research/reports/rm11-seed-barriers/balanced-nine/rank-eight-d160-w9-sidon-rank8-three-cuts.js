#!/usr/bin/env node
// Exact relaxed completions of the four known projected corrections.
const fs = require("node:fs");
const A = [0,1,2,4,8,16,32,64,57,86,115,124];
const sign = [1,1,1,1,1,1,1,1,1,1,-1,-1];
function pop(x) { let n=0; for(;x;x&=x-1) n++; return n; }
const cut=[], eligible=[];
for(let y=0;y<128;y++) {
  const c=A.filter(x=>pop(x&y)%2).length;
  if(y&&Math.min(c,12-c)===3) cut.push(y);
  if(A.reduce((v,x,i)=>v+sign[i]*(1-2*(pop(x&y)%2)),0)%3) eligible.push(y);
}
const bases=[];
function enumerate(B,mask,start,xor) {
  if(B.length===5) { bases.push([B,xor]); return; }
  for(let x=start;x<32;x++) if(!((mask>>>x)&1)) {
    let m=mask;
    for(let i=0;i<32;i++) if((mask>>>i)&1) m|=1<<(i^x);
    enumerate([...B,x],m,x+1,xor^x);
  }
}
enumerate([],1,1,0);
if(bases.length!==83328) throw Error("incomplete basis list");
const rows=fs.readFileSync(process.argv[2],"utf8").trim().split(/\n/).map(x=>x.trim().split(/\s+/).map(Number));
let total=0,minBases=Infinity;
for(const X of rows) {
  if(X.length!==4||(X[0]^X[1]^X[2]^X[3])!==0) throw Error("expected affine plane");
  const map=new Map([[0,0]]);
  for(const v of [X[1]^X[0],X[2]^X[0],1,2,4,8,16,32,64]) if(!map.has(v)) {
    const m=map.size;
    for(const [z,k] of [...map]) map.set(z^v,k|m);
  }
  const count=new Uint8Array(32),value=new Uint8Array(32),allowed=new Uint8Array(32);
  for(const d of cut) { const z=map.get(d); count[z>>2]++; value[z>>2]=z&3; }
  for(const x of eligible) { const z=map.get(x^X[0]); allowed[z>>2]|=1<<(z&3); }
  let basisCount=0,completions=0;
  for(const [B,t] of bases) {
    if(count[t]||B.some(b=>count[t^b]>1||!allowed[b])) continue;
    let ways=0;
    for(let T=0;T<4;T++) {
      let needed=T,ok=true,R=[1,0,0,0];
      for(const b of B) {
        const y=t^b;
        if(count[y]) {
          const z=T^value[y];
          if(!(allowed[b]>>z&1)) { ok=false; break; }
          needed^=z;
        } else {
          const S=[0,0,0,0];
          for(let z=0;z<4;z++) if(allowed[b]>>z&1)
            for(let a=0;a<4;a++) S[a^z]+=R[a];
          R=S;
        }
      }
      if(ok) ways+=R[needed];
    }
    if(ways) { basisCount++;completions+=ways; }
  }
  minBases=Math.min(minBases,basisCount);total+=completions;
  process.stdout.write(`${X.join(" ")}: ${basisCount} bases, ${completions} completions\n`);
}
console.log("three-cut count/bases/charts/minimum bases/total completions",cut.length,bases.length,rows.length,minBases,total);
if(rows.length===27&&total!==9508003) throw Error("unexpected completion census");
