"use strict";
const assert=require("node:assert/strict"), fs=require("node:fs");
const packet=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const p=3,mod=x=>(x%p+p)%p;
const mul=([a,b,z],[d,e,f])=>[mod(a+d),mod(b+e),mod(z+f+a*e)];
const E=Array.from({length:27},(_,i)=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)]);
const alt=([a,b,r])=>[a,b,mod(2*(a*b-r))];
const to=([a,b,z])=>[a,b,mod(a*b-2*z)];
const idx=([a,b,r])=>a+3*b+9*r;
const cosets=new Map();
for(let i=0;i<9;i++)for(let k=0;k<3;k++)cosets.set(mul([k,0,0],alt([0,i%3,Math.floor(i/3)])).join(","),i);
assert.equal(cosets.size,27);
const perm=E.map(g=>Array.from({length:9},(_,i)=>cosets.get(mul(alt([0,i%3,Math.floor(i/3)]),alt(g)).join(","))));
const comm=(a,b)=>idx(to(mul(alt(E[a]),alt(E[b]))))!==idx(to(mul(alt(E[b]),alt(E[a]))));
const groups=[];
for(const a of [1,2])for(const d of [1,2])for(let b=0;b<3;b++)for(let l=0;l<3;l++){
  const f=E.map(([x,y,r])=>idx([mod(a*x+b*y),mod(d*y),mod(a*d*r+l*y)]));
  assert.equal(new Set(f).size,27);
  assert(f[1]===1||f[1]===2);
  for(let i=0;i<27;i++)for(let j=0;j<27;j++){
    const k=idx(to(mul(alt(E[i]),alt(E[j]))));
    assert.equal(f[k],idx(to(mul(alt(E[f[i]]),alt(E[f[j]])))));
  }
  groups.push(f);
}
const code=([a,b,c,d])=>a*19683+b*729+c*27+d;
const lookup=new Map(packet.map(([x,W])=>[code(x),W]));
assert.equal(lookup.size,packet.length);
const eligible=E.map((_,i)=>i).filter(i=>perm[i].every((w,j)=>w!==j));
let rank2=0, reps=0;
const hist={};
for(const a of eligible)for(const b of eligible)for(const c of eligible)for(const d of eligible){
 const ids=[a,b,c,d];
 if(!ids.some((x,i)=>ids.slice(i+1).some(y=>comm(x,y))))continue;
 rank2++;
 if(comm(a,d))continue;
 if(ids.slice(0,-1).some((x,i)=>comm(x,ids[i+1])&&mod(E[x][1]+E[ids[i+1]][1])))continue;
 const k=code(ids);
 if(groups.some(f=>code(ids.map(i=>f[i]))<k))continue;
 reps++;
 const W=lookup.get(k);
 assert(W);
 assert(W.length===8||W.length===16);
 assert.equal(W.length,new Set(W).size);
 const A=Array.from({length:90},()=>new Set());
 const add=(i,j,f)=>f.forEach((y,x)=>{A[i*9+x].add(j*9+y);A[j*9+y].add(i*9+x);});
 for(let i=0;i<5;i++){add(i,5+i,perm[0]);if(i<4){add(i,i+1,perm[0]);add(5+i,6+i,perm[ids[i]]);}}
 for(let i=0;i<W.length;i++)assert(A[W[i]].has(W[(i+1)%W.length]));
 hist[W.length]=(hist[W.length]??0)+1;
}
assert.equal(reps,lookup.size);
console.log(JSON.stringify({automorphisms:groups.length,rank2,reps,hist}));
