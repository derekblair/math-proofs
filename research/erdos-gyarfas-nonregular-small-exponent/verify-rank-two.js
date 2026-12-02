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



const packet=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
assert.equal(packet.p3.length,13);assert.equal(packet.p5.length,13);
let histChecks=0,witnesses=0,missing=0,total=0;
for(const p of [3,5]){
 const mod=x=>(x%p+p)%p;
 // Upper-triangular tensor coordinates: third coordinate z, not doubled log.
 const mul=([a,b,z],[d,e,f])=>[mod(a+d),mod(b+e),mod(z+f+a*e)];
 const H=[];for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let z=0;z<p;z++)H.push([a,b,z]);
 const names=new Set();
 for(const row of packet["p"+p]){
   assert(!names.has(row.name));names.add(row.name);
   const E=templates[row.name];assert(E);
   const cases=p===3?row.results:row.all;
   assert.deepEqual(cases.map(x=>x.line),Array.from({length:p+1},(_,i)=>i));
   for(const a of cases){
     const line=a.line,ga=line===p?0:1,gb=line===p?1:line;
     const subgroup=Array.from({length:p},(_,k)=>[mod(k*ga),mod(k*gb),mod(ga*gb*k*k*((p+1)/2))]);
     const key=t=>t.join(",");
     // Match the search indices from independently enumerated actual cosets.
     const reps=Array.from({length:p*p},(_,i)=>{
       const X=line===p?i%p:0,Y=line===p?0:i%p,r=Math.floor(i/p);
       // The search uses lower-triangular doubled central coordinate.
       // r_lower = XY - 2*z_upper.
       const z=mod((X*Y-r)*((p+1)/2));
       return [X,Y,z];
     });
     const ci=new Map();
     reps.forEach((h,i)=>subgroup.forEach(k=>{
       const x=key(mul(k,h));assert(!ci.has(x));ci.set(x,i);
     }));
     assert.equal(ci.size,H.length);
     const n=Math.max(...E.flatMap(([a,b])=>[a,b]))+1;
     const A=Array.from({length:n*p*p},()=>[]);
     for(const [a,b,g] of E){
       const q=g===0?[1,0,0]:g===1?[0,1,0]:[0,0,0];
       reps.forEach((h,i)=>{
         const j=ci.get(key(mul(h,q)));assert(Number.isInteger(j));
         A[a*p*p+i].push(b*p*p+j);A[b*p*p+j].push(a*p*p+i);
       });
     }
     function verify(W){assert(W.length>=4&&(W.length&(W.length-1))===0);
       assert.equal(new Set(W).size,W.length);
       for(let i=0;i<W.length;i++)assert(A[W[i]].includes(W[(i+1)%W.length]));witnesses++;
     }
     if(p===5){assert(a.W);verify(a.W);continue;}
     const hist={};
     for(let origin=0;origin<A.length;origin++){
       const vis=new Uint8Array(A.length);vis[origin]=1;
       function walk(v,depth,first){
         for(const w of A[v]){
           if(w<origin)continue;
           if(w===origin){
             if(depth>=3&&first<v)hist[depth]=(hist[depth]??0)+1;
           }else if(!vis[w]){
             vis[w]=1;walk(w,depth+1,depth===1?w:first);vis[w]=0;
           }
         }
       }
       walk(origin,1,-1);
     }
     const rows=Object.keys(hist).sort().map(k=>[k,hist[k]]);
     assert.deepEqual(rows,Object.keys(a.hist).sort().map(k=>[k,a.hist[k]]));
     assert.deepEqual(Object.keys(a.W).sort(),Object.keys(hist).filter(k=>(k&(k-1))===0).sort());
     histChecks++;total+=Object.values(hist).reduce((x,y)=>x+y,0);
     if(!Object.keys(a.W).length)missing++;
     for(const W of Object.values(a.W)) verify(W);
   }
 }
}
console.log(JSON.stringify({histChecks,total,missing,witnesses}));
