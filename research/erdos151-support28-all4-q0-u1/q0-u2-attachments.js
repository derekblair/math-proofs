'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const conf=process.argv.slice(2);
function pop(n){let r=0;for(;n;n&=n-1)r++;return r;}
const V=n=>{const a=[];for(;n;n&=n-1)a.push(31-Math.clz32(n&-n));return a;};
const test={shells:0,isolates13:0,isolates14:0,isolates15:0,leaves:0,regular:0,negativeBalance:0,nodes:0,possible:0};
for(const path of conf)for(const line of fs.readFileSync(path,'utf8').trim().split('\n')){
 const {target,A}=JSON.parse(line), n=10;
 const edges=[];for(let i=0;i<n;i++)for(const j of V(A[i]&~((1<<(i+1))-1)))edges.push([i,j]);
 assert.equal(edges.length,21);
 const T=edges.reduce((s,[i,j])=>s+pop(A[i]&A[j]),0)/3;
 test.shells++;
 if(target.includes(0)){assert([13,14,15].includes(T));test['isolates'+T]++;continue;}
 if(target.includes(1)){assert.equal(T,13);test.leaves++;continue;}
 assert.equal(T,13);test.regular++;
 const r=A.map(x=>8-pop(x)), w=edges.map(([i,j])=>3-pop(A[i]&A[j])), b=r.map(x=>-x);
 for(const [k,[i,j]] of edges.entries()){b[i]+=w[k];b[j]+=w[k];}
 if(b.some(i=>i<0)){test.negativeBalance++;continue;}
 assert.equal(b.reduce((a,b)=>a+b,0),10);
 const paths=[];
 for(let m=0;m<1<<n;m++){
  const v=V(m);if(v.length!==3&&v.length!==4)continue;
  const d=v.map(i=>pop(A[i]&m)),inner=v.filter((x,k)=>d[k]===2);
  if(d.some(x=>x<1||x>2)||inner.length!==v.length-2||inner.some(i=>!b[i]))continue;
  const es=edges.map(([i,j],k)=>m>>i&1&&m>>j&1?k:-1).filter(k=>k>=0);
  paths.push({q:v.length,v,inner,es});
 }
 const dead=new Set(), sol=[];
 function visit(l,m){
  test.nodes++;
  if(!l&&!m)return b.every(x=>!x);
  const signature=[l,m,...r,...w,...b].join(',');
  if(dead.has(signature))return false;
  let options;
  for(let i=0;i<n;i++)if(b[i]){
   const a=paths.filter(p=>p.inner.includes(i)&&(p.q===3?l:m)&&p.inner.every(v=>b[v])&&p.v.every(v=>r[v])&&p.es.every(k=>w[k]));
   if(!options||a.length<options.length)options=a;
  }
  for(const p of options||[]){
   for(const v of p.v)r[v]--;for(const v of p.inner)b[v]--;for(const k of p.es)w[k]--;
   sol.push(p.v);
   if(visit(l-Number(p.q===3),m-Number(p.q===4)))return true;
   sol.pop();
   for(const v of p.v)r[v]++;for(const v of p.inner)b[v]++;for(const k of p.es)w[k]++;
  }
  dead.add(signature);return false;
 }
 if(visit(2,4)) {test.possible++;if(process.env.DUMP)fs.appendFileSync(process.env.DUMP,JSON.stringify({target,A,P:sol})+'\n');}
}
console.log(JSON.stringify(test));
