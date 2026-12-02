"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");

const bases={};
for(const v of ["t1:2:2","t2:2:2","t1:2:3","t2:2:4","t1:3:6","t2:2:5","t1:4:4","t2:3:3"]){
 const lengths=v.slice(1).split(":").map(Number),E=[];let n=2;
 lengths.forEach((L,i)=>{
  let u=0;for(let k=1;k<L;k++){E.push([u,n,0,0]);u=n++;}E.push([u,1,Number(i===1),Number(i===2)]);
 });
 bases[v]=[n,E.map(([a,b,x,y])=>[a,b,x?0:y?1:-1])];
}
for(const v of ["b1:3:3","b3:4:4"]){
 const [bridge,a,b]=v.slice(1).split(":").map(Number);let n=2;const E=[];
 for(const [base,L,x,y] of [[0,a,1,0],[1,b,0,1]]){
  let u=base;for(let k=1;k<L;k++){E.push([u,n,0,0]);u=n++;}E.push([u,base,x,y]);
 }
 let u=0;for(let k=1;k<bridge;k++){E.push([u,n,0,0]);u=n++;}E.push([u,1,0,0]);
 bases[v]=[n,E.map(([a,b,x,y])=>[a,b,x?0:y?1:-1])];
}
const templates={
 ladder:[[0,1,-1],[1,2,-1],[0,3,-1],[1,4,-1],[2,5,-1],[3,4,0],[4,5,1]],
 barbell1:[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,4,-1]],
 barbell2:[[0,1,-1],[1,2,-1],[2,3,-1],[0,3,0],[4,5,-1],[5,6,-1],[6,7,-1],[4,7,1],[0,8,-1],[4,8,-1]]
};
for(const [name,[_n,E]] of Object.entries(bases))templates[name]=E;

const U=[
  ...JSON.parse(fs.readFileSync(process.argv[2],"utf8")),
  ...JSON.parse(fs.readFileSync(process.argv[3],"utf8"))
].filter(r=>r.m===0);
assert.equal(Object.keys(templates).length,13);
assert.equal(U.length,13);
const mod=x=>(x%7+7)%7, gcd=(a,b)=>b?gcd(b,a%b):a;
const step=([v,x,y,r],[w,g,s])=>g===0?[w,x+s,y,r+y*s]:g===1?[w,x,y+s,r-x*s]:[w,x,y,r];
for(const {name,W} of U){
  const es=new Map();
  for(const [u,v,g] of templates[name]){
    if(!es.has(u))es.set(u,[]);
    if(!es.has(v))es.set(v,[]);
    es.get(u).push([v,g,1]);es.get(v).push([u,g,-1]);
  }
  const directions=new Set();
  for(const start of es.keys()){
    function dfs(q,vis){
      for(const e of es.get(q[0])){
        const z=step(q,e),[v,x,y]=z;
        if(v===start){
          const d=vis.size;
          if(d<4||(d&(d-1))!==0||gcd(Math.abs(x),Math.abs(y))!==1)continue;
          const s=x<0||x===0&&y<0?-1:1;directions.add((s*x)+","+(s*y));
        } else if(!vis.has(v)) {
          vis.add(v);dfs(z,vis);vis.delete(v);
        }
      }
    }
    dfs([start,0,0,0],new Set([start]));
  }
  let q=[W[0],0,0,0];const A=[];
  for(let i=0;i<W.length;i++){
    assert.equal(q[0],W[i]);A.push(q);const v=W[(i+1)%W.length];
    const e=es.get(q[0]).find(e=>e[0]===v);assert(e);q=step(q,e);
  }
  assert(W.length===32||W.length===64);
  assert.deepEqual(q,[W[0],0,0,0]);
  const tally=Array.from({length:8},()=>new Set());
  const shortcuts=Array(8).fill(0);
  for(let j=0;j<A.length;j++)for(let i=0;i<j;i++){
    const [u,x,y,r]=A[i], [v,X,Y,R]=A[j];
    if(u!==v)continue;
    const a=x-X,b=y-Y,h=r-R-y*X+x*Y;
    assert(Math.abs(a)<=5&&Math.abs(b)<=5);
    if(!a&&!b){assert(h!==0&&Math.abs(h)<=10);continue;}
    const k=gcd(Math.abs(a),Math.abs(b))*(a<0||a===0&&b<0?-1:1);
    const dir=(a/k)+","+(b/k);
    let slope=7,ratio=0;
    if(mod(a)){slope=0;while(mod(slope*a-b))slope++;}
    while(mod(ratio*k-h))ratio++;
    const K=Math.abs(k);
    if((K&(K-1))===0&&directions.has(dir)){shortcuts[slope]++;continue;}
    tally[slope].add(dir+":"+ratio);
  }
  const counts=tally.map(s=>s.size);
  assert(counts.every(n=>n<7));
  console.log(JSON.stringify({name, directions:[...directions].sort(), counts, shortcuts}));
}
