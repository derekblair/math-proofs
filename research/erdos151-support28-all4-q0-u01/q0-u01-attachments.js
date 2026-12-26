'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const U=+process.env.U;assert([0,1].includes(U));
function pop(n){let r=0;for(;n;n&=n-1)r++;return r;}
const V=n=>{const a=[];for(;n;n&=n-1)a.push(31-Math.clz32(n&-n));return a;};
const out={shells:0,isolate:0,leaf:0,initialBalance:0,branchBalance:0,nonedgeMatch:0,nodes:0,possible:0,unknown:0},tri={};
for(const file of process.argv.slice(2))for(const line of fs.readFileSync(file,'utf8').trim().split('\n')){
 const {target,A}=JSON.parse(line), n=10;
 const edges=[];for(let i=0;i<n;i++)for(const j of V(A[i]&~((1<<(i+1))-1)))edges.push([i,j]);
 assert.equal(edges.length,19+U);
 const T=edges.reduce((s,[i,j])=>s+pop(A[i]&A[j]),0)/3;
 tri[[Math.min(...target),T]]=(tri[[Math.min(...target),T]]||0)+1;
 out.shells++;
 const excess=42-2*U-3*(19+U)+3*T-15;assert(excess>=0);
 if(target.includes(0)&&8-U>excess){out.isolate++;continue;}
 if(target.includes(1)&&4-U>excess){out.leaf++;continue;}
 const r0=A.map(x=>8-pop(x)), w0=edges.map(([i,j])=>3-pop(A[i]&A[j]));
 assert(w0.every(x=>x>=0));
 const path3=[],path4=[];
 for(let m=0;m<1<<n;m++){
  const v=V(m);if(v.length!==3&&v.length!==4)continue;
  const d=v.map(i=>pop(A[i]&m)),inner=v.filter((x,k)=>d[k]===2);
  if(d.some(x=>x>2))continue;
  if(v.length===4&&d.slice().sort().join('')!=='1122')continue;
  if(v.length===3&&!['011','112'].includes(d.slice().sort().join('')))continue;
  const es=edges.map(([i,j],k)=>m>>i&1&&m>>j&1?k:-1).filter(k=>k>=0);
  const p={v,inner,es};
  (v.length===3?path3:path4).push(p);
 }
 let possible=false,unknown=false,steps=0;const budget=Number(process.env.BUDGET||500000);
 for(const [h2,h1,l,m] of U===0?[[9,0,0,6]]:[[8,1,1,5],[9,0,2,4]]){
  const dead=new Set(),r=r0.slice(),w=w0.slice(),rel=[];
  for(let j=0;j<n;j++)rel.push(edges.flatMap(([a,b],i)=>a===j||b===j?[i]:[]));
  function pair(deg,single){
   if(deg.some(x=>x<0))return false;
   if(single){for(let i=0;i<n;i++)if(deg[i]){deg[i]--;if(pair(deg,false))return true;deg[i]++;}return false;}
   const i=deg.indexOf(Math.max(...deg));if(!deg[i])return true;
   deg[i]--;
   for(let j=0;j<n;j++)if(j!==i&&deg[j]&&!(A[i]>>j&1)){deg[j]--;if(pair(deg,false))return true;deg[j]++;}
   deg[i]++;return false;
  }
  function rec(l,m){
   out.nodes++;if(++steps>budget){unknown=true;return false;}
   const signature=[l,m,...r,...w].join(',');if(dead.has(signature))return false;
   const b=r.map((x,i)=>rel[i].reduce((a,j)=>a+w[j],0)-x);
   if(b.reduce((s,x)=>s+Math.max(0,x),0)>l+2*m){if(l+m===6)out.initialBalance++;else out.branchBalance++;return false;}
   if(!l&&!m){
    const hE=w.reduce((a,b)=>a+b,0);
    if(hE>h2)return false;
    const d=b.map(x=>-x);
    if(d.reduce((a,b)=>a+b,0)!==2*(h2-hE)+h1)return false;
    out.nonedgeMatch++;return pair(d,h1);
   }
   const test=p=>p.v.every(i=>r[i]>0)&&p.es.every(j=>w[j]>0);
   const types=[l?path3.filter(test):[],m?path4.filter(test):[]];
   if(l&&!types[0].length||m&&!types[1].length)return false;
   let opts;
   for(let i=0;i<n;i++)if(b[i]>0){
    const a=types.flatMap((T,j)=>T.filter(p=>p.inner.includes(i)).map(p=>[p,j]));
    if(!opts||a.length<opts.length)opts=a;
   }
   if(!opts){const j=!l?1:!m?0:Number(types[1].length<types[0].length);opts=types[j].map(p=>[p,j]);}
   for(const [p,j] of opts){
    for(const i of p.v)r[i]--;for(const k of p.es)w[k]--;
    const hit=rec(l-(j===0),m-(j===1));
    for(const i of p.v)r[i]++;for(const k of p.es)w[k]++;
    if(hit)return true;
    if(unknown)return false;
   }
   dead.add(signature);return false;
  }
  if(rec(l,m)){possible=true;break;}
  if(unknown)break;
 }
 if(possible){out.possible++;if(process.env.DUMP)fs.appendFileSync(process.env.DUMP,JSON.stringify({target,A,T})+'\n');}
 else if(unknown)out.unknown++;
}
console.log(JSON.stringify({out,tri}));
