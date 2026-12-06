// Independent exact check of short maximum-forward patterns and finite descent arithmetic.
function need(ok,msg){if(!ok)throw Error(msg);}
function perms(pool){
 if(!pool.length)return [[]];
 return pool.flatMap((v,i)=>perms(pool.filter((_,j)=>i!==j)).map(p=>[v,...p]));
}
const levels={};
for(let h=3;h<=6;h++){
 const V=Array.from({length:h},(_,i)=>i), P=perms(V), edges=[];
 for(let i=0;i<h;i++)for(let j=i+2;j<h;j++)edges.push([i,j]);
 let patterns=0, comparisons=0;
 for(let w=0;w<2**edges.length;w++){
  const D=V.map(()=>V.map(()=>0));
  for(let v=0;v+1<h;v++)D[v][v+1]=1;
  edges.forEach(([v,u],i)=>{D[v][u]=(w>>i)&1;});
  for(let v=0;v<h;v++)for(let u=v+1;u<h;u++)D[u][v]=1-D[v][u];
  function score(A){let a=0;for(let i=0;i<h;i++)for(let j=i+1;j<h;j++)a+=D[A[i]][A[j]];return a;}
  const f=score(V);
  if(P.some(A=>score(A)>f))continue;
  patterns++;
  const delta=V.map(i=>2*V.slice(0,i).reduce((s,j)=>s+D[j][i],0)-i);
  for(const p of V)for(const v of V)if(p!==v){
   const possible=V.filter(i=>i!==v&&D[i][p]);
   for(let S=0;S<2**possible.length;S++){
    let ell=0;for(let i=0;i<possible.length;i++)ell+=(S>>i)&1;
    const other=h-2-ell;
    need(delta[v]-delta[p]<=2*other+1,"Offset inequality");
    comparisons++;
   }
  }
 }
 need(patterns===[2,4,17,108][h-3],"Wrong median model count");
 levels[h]={patterns,comparisons};
}
const fs=require("node:fs");
const crypto=require("node:crypto");
need(process.argv.length===3,"usage: node finite-transfer-control.js ../sumner-deficit17-stable-complete/host63-replay.log");
const W={};
const shardIds=new Set();
const bytes=fs.readFileSync(process.argv[2]);
need(crypto.createHash("sha256").update(bytes).digest("hex")==="f8a96d696bcc92fdf4238c390001a73f0a95f457898208272462eeccce106fd9","Unexpected host63 evidence SHA-256");
for(const line of bytes.toString("utf8").split("\n")){
 if(!line.startsWith("{"))continue;
 const rec=JSON.parse(line);
 if(!Object.hasOwn(rec,"shard"))continue;
 need(!shardIds.has(rec.shard)&&rec.shard>=0&&rec.shard<64,"Duplicate or invalid shard");
 shardIds.add(rec.shard);
 let local=0;
 for(const [e,row] of Object.entries(rec.stats)){
  need(+e>=2&&+e<=7&&row.unclosed===0,"Unexpected row in sealed replay");
  need(Object.values(row.widths).reduce((a,b)=>a+b,0)===row.count,"Incomplete shard row");
  local+=row.count;
  W[e]??={};
  for(const [h,count] of Object.entries(row.widths)){
   need(+h>=3&&+h<=6&&Number.isInteger(count)&&count>0,"Unexpected width row");
   W[e][h]=(W[e][h]??0)+count;
  }
 }
 need(local===rec.total,"Incomplete shard");
}
need(shardIds.size===64,"Expected all 64 immutable stable-host shards");
const expected={2:{3:1074868,4:58574,5:1214},3:{3:125896,4:18356,5:297,6:1},
4:{3:99019,4:17086,5:130},5:{3:48694,4:8767,5:25},6:{3:27035,4:5649,5:271},7:{3:26137,4:7595}};
need(JSON.stringify(W)===JSON.stringify(expected),"Stable replay differs from the transfer census");
const receipts={};
for(const removed of [1,2,3]){
 let total=0,covered=0,exception={};
 for(const [e0,w] of Object.entries(W))for(const [h0,count] of Object.entries(w)){
  const e=+e0,h=+h0,q=Math.floor(e/2),s=14-e;
  let slack=100;
  for(let ell=0;ell<=h-2;ell++){
   const r=h-2-ell,m=16-q-ell;
   // A maximal remote b=s is covered by the last-three lemma.
   slack=Math.min(slack,2*m-2*removed-(2*(s-3)+Math.min(h-1,2*r+1)));
  }
  let hub=true;
  for(let ell=0;ell<h;ell++)if(2*(e-1)>2*(16-q-ell)-2*removed)hub=false;
  total+=count;
  if(slack>=0&&hub)covered+=count;else exception[e+","+h]={slack,hub,count};
 }
 need(total===1519614,"Wrong stable width total");
 receipts[33-removed]={total,covered,exception};
}
need(receipts[31].covered===1519614&&receipts[32].covered===1519614,"Finite descent");
console.log(JSON.stringify({levels,receipts}));

