import assert from "node:assert/strict";
let rng=3901228;
const rand=(n)=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return (rng>>>8)%n;};
let trials=0,replays=0,activePorts=0,retainedLeaves=0,maps=0;
for(let trial=0;trial<240;trial++){
 const n=7, B=new Set([trial%3,(trial+1)%3,3]);
 const size=n+10+rand(50),G=[];
 const get=()=>rand(10)<2?rand(n):rand(G.length);
 for(let j=0;j<size;j++)G.push(j<n?null:[get(),j>n+2&&j%3===0?j-1:get(),[6,6,8,14,7,rand(16)][rand(6)]]);
 const out=size-1,F=Array(size).fill(0);
 const use=(j)=>{if(!G[j])return;const [a,b]=G[j];for(const x of [a,b]){if(F[x]++===0)use(x);}};
 use(out);
 const bit=(f,a,b)=>(f>>(2*a+b))&1;
 const raw=(x)=>{
  const z=Array(size);for(let j=0;j<size;j++){const q=G[j];z[j]=q?bit(q[2],z[q[0]],z[q[1]]):(x>>j)&1;}return z;
 };
 const table=Array.from({length:1<<n},(_,x)=>raw(x));
 const mask=[...B].reduce((m,b)=>m|(1<<b),0);
 const active=G.map((_,j)=>table.some((g,x)=>g[j]!==table[x&~mask][j]));
 const shared=j=>j>=n&&F[j]>=2;
 const roots=[...G.keys()].filter(j=>shared(j)&&active[j]);roots.push(out);
 const Q=roots.slice(0,-1).reduce((s,j)=>s+F[j],0);
 let L=0;
 for(let j=n;j<size;j++)if(F[j]||j===out)for(const v of G[j].slice(0,2))if(B.has(v))L++;
 for(let data=0;data<1<<n;data++)if(!(data&mask)){
  const outside=table[data];
  let sumLeaves=0,sumMaps=0;
  const compiler=(j,root)=>{
   if(j<n)return B.has(j)?{leaf:j}:{con:outside[j]};
   if(j!==root&&shared(j))return active[j]?{leaf:j}:{con:outside[j]};
   const [a,b,f]=G[j],U=compiler(a,root),V=compiler(b,root);
   if("con"in U&&"con"in V)return {con:bit(f,U.con,V.con)};
   if("con"in U)return append(V,[bit(f,U.con,0),bit(f,U.con,1)]);
   if("con"in V)return append(U,[bit(f,0,V.con),bit(f,1,V.con)]);
   return {U,V,f};
  };
  const append=(v,f)=>v.unary?{V:v.V,unary:v.unary.map(x=>f[x])}:{V:v,unary:f};
  const plan=roots.map(j=>[j,compiler(j,j)]);
  const stats=o=>{if("leaf"in o)sumLeaves++;else if(o.unary){sumMaps++;stats(o.V);}else if(!("con"in o)){stats(o.U);stats(o.V);}};
  for(const [,t] of plan)stats(t);
  assert(sumLeaves<=L+Q);assert(sumMaps<=2*sumLeaves);
  maps+=sumMaps;retainedLeaves+=sumLeaves;
  for(let inp=0;inp<1<<n;inp++)if((inp&~mask)===data){
   const z=[];
   const evalTree=o=>"con"in o?o.con:"leaf"in o?(o.leaf<n?(inp>>o.leaf)&1:z[o.leaf]):o.unary?o.unary[evalTree(o.V)]:bit(o.f,evalTree(o.U),evalTree(o.V));
   for(const [j,t] of plan){z[j]=evalTree(t);assert.equal(z[j],table[inp][j]);}
   replays++;
  }
 }
 activePorts+=Q;trials++;
}
console.log({trials,replays,activePorts,retainedLeaves,maps});
