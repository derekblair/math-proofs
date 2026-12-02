"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const packet=process.argv.slice(2).map(path=>JSON.parse(fs.readFileSync(path,"utf8")));
const mod=x=>(x%3+3)%3, mul=([a,b,z],[d,e,f])=>[mod(a+d),mod(b+e),mod(z+f+a*e)];
const from=([a,b,r])=>[a,b,mod(2*(a*b-r))];
const index=([a,b,z])=>a+3*b+9*mod(a*b-2*z);
const items=Array.from({length:27},(_,i)=>from([i%3,Math.floor(i/3)%3,Math.floor(i/9)]));
const tt=items.map(g=>items.map(h=>index(mul(g,h))));
const iv=tt.map(row=>row.indexOf(0));
const reps=Array.from({length:9},(_,i)=>from([0,i%3,Math.floor(i/3)]));
const c=new Map();
reps.forEach((x,i)=>{for(let k=0;k<3;k++){const key=mul([k,0,0],x).join(",");assert(!c.has(key));c.set(key,i);}});
assert.equal(c.size,27);
const action=items.map(g=>reps.map(x=>c.get(mul(x,g).join(","))));
const fix=action.map(row=>row.some((v,i)=>v===i));
const subgroupController=[];
for(let a=0;a<27;a++)for(let b=0;b<27;b++) {
  if(a!==1&&a!==2)continue;
  const z=tt[tt[tt[a][b]][iv[a]]][iv[b]];
  if(z===0)continue;
  const f=items.map(h=>{
    const [x,y,t]=h;let i=0;
    // In upper tensor coordinates x,y,z normal form is v^y u^x c^z,
    // where c=[u,v] has upper coordinate +1.
    for(let s=0;s<y;s++)i=tt[i][b];
    for(let s=0;s<x;s++)i=tt[i][a];
    for(let s=0;s<t;s++)i=tt[i][z];
    return i;
  });
  assert.equal(new Set(f).size,27);
  for(let j=0;j<27;j++)for(let k=0;k<27;k++)assert.equal(f[tt[j][k]],tt[f[j]][f[k]]);
  subgroupController.push(f);
}
assert.equal(subgroupController.length,36);
const good=new Set(["t1:2:2","t2:2:2","b2:4:4","t2:2:4","t2:2:5","t2:3:3","b1:3:3"]);
const canonEdges=(E)=>E.map(([x,y])=>x+":"+y).sort();
function make(n,f){const E=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(f(a,b))E.push([a,b]);return E;}
const ladders=m=>make(2*m,(a,b)=>b-a===m||((a<m)===(b<m)&&(b-a===1||b-a===m-1)));
const graphs={K4:make(4,()=>true),K33:make(6,(a,b)=>a<3&&b>=3),trianglePrism:ladders(3),cube:ladders(4),Petersen:make(10,(a,b)=>b-a===5||b<5&&(b-a===1||b-a===4)||a>=5&&(b-a===2||b-a===3))};
assert.deepEqual(packet.map(r=>r.name).sort(),Object.keys(graphs).sort());
const key=x=>x.join(",");
for(const r of packet){
 const {n,E,T,no,name}=r;
 assert.deepEqual(canonEdges(graphs[name]),canonEdges(E));
 assert.deepEqual(canonEdges(T.concat(no)),canonEdges(E));
 const C=Array.from({length:n},(_,i)=>i);
 for(const [a,b] of T){
   assert(C[a]!==C[b]);const q=C[a],z=C[b];for(let i=0;i<n;i++)if(C[i]===q)C[i]=z;
 }
 assert.equal(new Set(C).size,1);
 const edg=[];
 for(const [a,b] of E){const j=no.findIndex(([v,w])=>v===a&&w===b);
   (edg[a]??=[]).push([b,j,1]);(edg[b]??=[]).push([a,j,-1]);
 }
 const shapes=new Map();
 for(let i=0;i<no.length;i++)for(let j=0;j<i;j++){
   // Repeatedly delete any degree-one edge from the two-chord spanning graph.
   let V=T.concat([no[i],no[j]]),changed=true;
   while(changed){
     const deg=Array(n).fill(0);V.forEach(([a,b])=>{deg[a]++;deg[b]++;});
     const W=V.filter(([a,b])=>deg[a]>1&&deg[b]>1);changed=W.length!==V.length;V=W;
   }
   const G=Array.from({length:n},()=>[]);V.forEach(([a,b])=>{G[a].push(b);G[b].push(a);});
   const hubs=G.map((x,i)=>x.length===3?i:-1).filter(i=>i>=0);assert.equal(hubs.length,2);
   const used=new Set(),arms=[],bells=[];
   for(const o of hubs)for(const u of G[o]){
     const kk=(a,b)=>Math.min(a,b)*n+Math.max(a,b);if(used.has(kk(o,u)))continue;
     let a=o,b=u,L=1;used.add(kk(a,b));
     while(G[b].length===2){const v=G[b].find(v=>v!==a);a=b;b=v;L++;used.add(kk(a,b));}
     (b===o?bells:arms).push(L);
   }
   const f=bells.length?"b"+arms[0]+":"+bells.sort((a,b)=>a-b).join(":"):"t"+arms.sort((a,b)=>a-b).join(":");
   if(good.has(f))(shapes.get(i)??(shapes.set(i,[]),shapes.get(i))).push(j);
 }
 // Independently enumerate all 4- and 8-cycles by fixed-length torches.
 const check=Array.from({length:no.length},()=>[]);
 for(const len of [4,8])for(let s=0;s<n;s++){
   const V=[s], trace=[];
   function dfs(x){
     if(V.length===len){
       const e=edg[x].find(([v])=>v===s);if(e&&V[1]<x){
         const W=trace.concat([e]).filter(e=>e[1]>=0);assert(W.length);
         check[Math.max(...W.map(e=>e[1]))].push(W);
       }return;
     }
     for(const e of edg[x])if(e[0]>s&&!V.includes(e[0])){
        V.push(e[0]);trace.push(e);dfs(e[0]);V.pop();trace.pop();
     }
   }dfs(s);
 }
 assert.equal(check.reduce((s,x)=>s+x.length,0),r.cycleCount);
 const seen=new Map(r.rows.map(([g,W])=>[key(g),W]));assert.equal(seen.size,r.rows.length);
 const g=[];const hist={};let nchecks=0,leaf=0;
 // An integer mask of stabilizers checks a different canonical-prefix replay.
 function enumerate(i,F){
   if(i===no.length){
     leaf++;
     if(g.every((a,i)=>g.slice(0,i).every(b=>tt[a][b]===tt[b][a])))return;
     const W=seen.get(key(g));assert(W);assert(W.length===8||W.length===16);
     assert.equal(W.length,new Set(W).size);nchecks++;
     for(let i=0;i<W.length;i++){
       const a=W[i],b=W[(i+1)%W.length],u=Math.floor(a/9),v=Math.floor(b/9);
       const e=edg[u].find(([x])=>x===v);assert(e);
       const h=e[1]<0?0:e[2]>0?g[e[1]]:iv[g[e[1]]];
       assert.equal(action[h][a%9],b%9);
     }
     hist[W.length]=(hist[W.length]??0)+1;return;
   }
   for(let x=0;x<27;x++){
     let rest=0n,min=x;
     for(let t=0;t<36;t++)if((F>>BigInt(t))&1n){
       const y=subgroupController[t][x];min=Math.min(min,y);if(y===x)rest|=1n<<BigInt(t);
     }
     if(min!==x)continue;
     if((shapes.get(i)??[]).some(j=>tt[x][g[j]]!==tt[g[j]][x]))continue;
     g.push(x);
     let keep=true;
     for(const W of check[i]){
       let h=0;for(const [_,j,s] of W)h=tt[h][s>0?g[j]:iv[g[j]]];
       if(fix[h]){keep=false;break;}
     }
     if(keep)enumerate(i+1,rest);
     g.pop();
   }
 }
 enumerate(0,(1n<<36n)-1n);
 assert.equal(leaf,r.leaves);
 assert.equal(nchecks,seen.size);
 assert.deepEqual(hist,r.hist);
 console.log(JSON.stringify({name,leaf,nchecks,hist}));
}
