"use strict";
const fs=require("node:fs");
const edges=Array.from({length:8},(_,x)=>Array.from({length:7-x},(_,i)=>[x,x+i+1])).flat();
const rects=[3,5,9];
function columns(z){
 const qMask=Array.from({length:16},()=>[]);
 const sAt=Array.from({length:8},()=>Array(4).fill(-1));
 const members=m=>[0,1,2,3].filter(x=>m>>x&1);
 const bits=m=>edges.map((_,i)=>i).filter(i=>m>>i&1);
 for(let i=0;i<4;i++){
  const a=bits(z.complementMatchingMasks[i]);
  if(a.length!==4)throw Error("invalid factor");
  for(const [k,e] of a.entries())for(const j of edges[e]){
   if(sAt[j][i]!==-1)throw Error("factor not matching");sAt[j][i]=k;
  }
 }
 for(const [l,S] of rects.entries()){
  const A=[new Set(),new Set()], B=[new Set(),new Set()];
  for(let k=0;k<4;k++){
   const e=(z.rectangleCodes[l]>>(5*k))&31;
   if(!edges[e])throw Error("invalid cell");
   for(const j of edges[e]){
    if(A[k>>1].has(j)||B[k&1].has(j))throw Error("rectangle is not disjoint");
    A[k>>1].add(j);B[k&1].add(j);
   }
  }
  qMask[S]=A;qMask[15^S]=B;
 }
 const index=new Map(), R=[], data=[];
 const col=k=>{if(!index.has(k))index.set(k,index.size);return index.get(k);};
 const s=(a,c)=>4*a+c;
 const pp=(u,v)=>`P/${Math.min(u,v)}/${Math.max(u,v)}`;
 const row=(kind,points,keys)=>{R.push(keys.map(col));data.push({kind,points});};
 const qLabels=[3,5,6,9,10,12];
 for(let z=0;z<8;z++)for(const S of qLabels)for(let q=0;q<2;q++){
  if(qMask[S][q].has(z))continue;
  let [a,b]=members(15^S);
  let iD=2*S+q;
  for(let c=0;c<4;c++)if(c!==sAt[z][a])for(let d=0;d<4;d++)if(d!==sAt[z][b]){
   const u=s(a,c),v=s(b,d);
   row("0112",[z,iD,u,v],[`ZD/${z}/${iD}`,`ZS/${z}/${u}`,`ZS/${z}/${v}`,`DS/${iD}/${u}`,`DS/${iD}/${v}`,pp(u,v)]);
  }
 }
 for(let x=0;x<4;x++)for(let y=4;y<8;y++)for(let z=8;z<12;z++)for(let w=12;w<16;w++){
  row("1111",[x,y,z,w],[pp(x,y),pp(x,z),pp(x,w),pp(y,z),pp(y,w),pp(z,w)]);
 }
 if(index.size!==336||R.length!==688)throw Error("candidate incidence invariant");
 return {R,data,n:index.size,qMask};
}
const qLabels=[3,5,6,9,10,12];
const depth=(j,b)=>24+2*qLabels.indexOf(j)+b;
const bitmap=l=>l.reduce((u,i)=>u|(1n<<BigInt(i)),0n);
const blocksOf=(z,rows)=>{
 const lines=[];
 for(let p=0;p<4;p++){
  const a=edges.filter((_,i)=>z.complementMatchingMasks[p]>>i&1);
  a.forEach(([u,v],k)=>lines.push([u,v,8+4*p+k,36+p]));
 }
 for(let j=0;j<3;j++)for(let k=0;k<4;k++){
  const [a,b]=edges[(z.rectangleCodes[j]>>(5*k))&31];
  lines.push([a,b,depth(rects[j],k>>1),depth(15^rects[j],k&1)]);
 }
 for(const x of rows){
  if(x.kind==="0112"){const [a,q,u,v]=x.points;lines.push([a,depth(q>>1,q&1),8+u,8+v]);}
  else lines.push(x.points.map(z=>z+8));
 }
 return lines;
};
const rootShared=(s)=>bitmap([depth(s,0),depth(s,1),...[0,1,2,3].filter(i=>!(s>>i&1)).map(i=>36+i)]);
function opposite(seed,rows){
 const L=blocksOf(seed,rows).map(bitmap), all=(1n<<40n)-1n;
 if(new Set(L).size!==L.length)throw Error('duplicate block');
 const D=[], counts=[];
 for(const s of rects){
  const a=rootShared(s),b=rootShared(15^s);
  if(a&b)throw Error('opposite lines overlap');
  const target=all^a^b;
  const ids=Array.from({length:40},(_,i)=>i).filter(x=>target>>BigInt(x)&1n);
  const B=L.filter(l=>(l&target)===l);
  const sAt=new Map(ids.map((i,j)=>[i,j]));
  const cols=ids.map(i=>B.flatMap((l,k)=>l>>BigInt(i)&1n?[k]:[]));
  const sols=[];
  let nodes=0, aborted=false;
  const cap=200000;
  function visit(rem,U){
   if(++nodes>cap){aborted=true;return;}
   if(rem===0n){sols.push(U.slice());return;}
   let pick=null;
   for(const i of ids)if(rem>>BigInt(i)&1n){
    const ext=cols[sAt.get(i)].filter(j=>(B[j]&rem)===B[j]);
    if(!ext.length)return;
    if(pick===null||ext.length<pick.length)pick=ext;
   }
   for(const j of pick){U.push(B[j]);visit(rem^B[j],U);U.pop();if(aborted)return;}
  }
  visit(target,[]);
  if(aborted)return {status:'budget',counts};
  counts.push(sols.length);
  if(!sols.length)return {status:'no-opposite-cover',counts};
  D.push(sols.map(s=>new Set(s)));
 }
 function ok(a,b){let j=0;for(const u of a)if(b.has(u)&&++j>1)return false;return true;}
 let tried=0;
 for(const x of D[0])for(const y of D[1]){
  if(++tried>1000000)return {status:'budget',counts};
  if(ok(x,y))for(const z of D[2]){
   if(++tried>1000000)return {status:'budget',counts};
   if(ok(x,z)&&ok(y,z))return {status:'compatible',counts};
  }
 }
 return {status:'no-compatible-opposite-cover',counts};
}
const {makePlan}=require('./boundary');
const boundaryPlan=(seed,data)=>makePlan(blocksOf(seed,[]).slice(16),data);
function solve(model,limit,use,geometry,seed,partial=false,coupled=false) {
 const {R,n,data}=model;
 const cols=Array.from({length:n},()=>[]), pointRows=Array.from({length:16},()=>[]);
 for(const [i,row] of R.entries()){
  for(const j of row)cols[j].push(i);
  if(i>=432)for(const p of data[i].points)pointRows[p].push(i);
 }
 const active=new Uint8Array(R.length).fill(1), covered=new Uint8Array(n);
 const sizes=Int16Array.from(cols,c=>c.length), nz=Int16Array.from(cols,c=>c.filter(r=>r<432).length);
 const av=Int16Array.from(pointRows,c=>c.length), got=new Int8Array(16);
 let nodes=0,end=false,solution=null,pointPrunes=0,forcedPoint=0,forcedClique=0;
 const guard={roots:null,leaf:{},sample:null};
 const learn=partial?boundaryPlan(seed,data):null;
 let applications=0,failed=[0,0,0,0],coupledCalls=0,coupledRejects=0;
 if(geometry){
  guard.roots=opposite(seed,data);
  if(guard.roots.status.startsWith('no-'))return {status:'guard-none',nodes:0,pointPrunes,forcedPoint,forcedClique,guard};
 }
 function take(r,chosen,go,depth){
  const off=[];
  if(r>=432)for(const p of data[r].points)got[p]++;
  for(const k of R[r]){
   if(covered[k])throw Error('row intersects covered column');
   covered[k]=1;
   for(const x of cols[k])if(active[x]){
    active[x]=0;off.push(x);
    for(const y of R[x]){sizes[y]--;if(x<432)nz[y]--;}
    if(x>=432)for(const p of data[x].points)av[p]--;
   }
  }
  chosen.push(r);go(depth+R[r].length,chosen);chosen.pop();
  for(const x of off){
   active[x]=1;
   for(const y of R[x]){sizes[y]++;if(x<432)nz[y]++;}
   if(x>=432)for(const p of data[x].points)av[p]++;
  }
  for(const k of R[r])covered[k]=0;
  if(r>=432)for(const p of data[r].points)got[p]--;
 }
 function run(d,chosen) {
  if(++nodes>limit){end=true;return;}
  if(learn&&d<n&&nodes%64===1){
   applications++;
   const g=learn.active(active,chosen);
   if(!g.ok){failed[g.reason]++;return;}
  }
  if(coupled&&d>=216&&d<n&&nodes%64===1){
   coupledCalls++;
   const picked=new Set(chosen), A=data.filter((_,i)=>active[i]||picked.has(i));
   const q=require('./coupled').solve(seed,A);
   if(q.status.startsWith('no-')){coupledRejects++;return;}
  }
  if(d===n){
   if(geometry){
    const x=opposite(seed,chosen.map(i=>data[i]));guard.leaf[x.status]=(guard.leaf[x.status]??0)+1;
    if(guard.sample===null)guard.sample=x;
    if(x.status.startsWith('no-'))return;
   }
   solution=chosen.slice();return;
  }
  let j=-1,m=32767;
  for(let k=0;k<n;k++)if(!covered[k]&&sizes[k]<m){j=k;m=sizes[k];if(m===0)return;}
  if(j<0)throw Error('no next column');
  if(use){
   let must=-1;
   for(let p=0;p<16;p++){
    if(got[p]>2||got[p]+av[p]<2){pointPrunes++;return;}
    if(must<0&&av[p]>0&&got[p]+av[p]===2)must=pointRows[p].find(r=>active[r]);
   }
   if(must>=0){forcedPoint++;take(must,chosen,run,d);return;}
   if(m>1&&nz[j]===0){
    // Scan only candidate cliques incident with a currently forced residual column.
    // We need not find every safe forced clique for correctness.
    for(const r of cols[j])if(active[r]&&r>=432&&R[r].every(k=>nz[k]===0)){
     forcedClique++;take(r,chosen,run,d);return;
    }
   }
  }
  for(const r of cols[j])if(active[r]){
   take(r,chosen,run,d);if(solution||end)return;
  }
 }
 run(0,[]);
 if(solution){
  const cov=new Set();for(const r of solution)for(const c of R[r]){if(cov.has(c))throw Error('repeat column');cov.add(c);}
  if(cov.size!==n||solution.length!==56||solution.filter(x=>data[x].kind==='1111').length!==8)throw Error('cover size');
 }
 return {nodes:Math.min(nodes,limit),status:solution?'exterior':end?'budget':geometry||coupled?'guard-none':'none',pointPrunes,forcedPoint,forcedClique,guard,boundary:{applications,failed},...(coupled?{coupledCalls,coupledRejects}:{}),lines:solution?.map(i=>data[i])};
}
module.exports={opposite,blocksOf,columns,solve,boundaryPlan};
if(!module.parent){
 const pars=process.argv.slice(2);
const input=pars[0], start=Number(pars[1]??0), count=Number(pars[2]??1), budget=Number(pars[3]??100000);
if(!input||![start,count,budget].every(Number.isSafeInteger)||start<0||count<1||budget<1)throw Error("usage: node exterior.js reps.jsonl [start [count [nodeBudget]]]");
const inputLines=fs.readFileSync(input,"utf8").trimEnd().split("\n");

 const use=process.env.TOMAR_PROP!=='0', geom=process.env.TOMAR_OPPOSITE==='1';
 for(let i=start;i<Math.min(start+count,inputLines.length);i++){
  const s=JSON.parse(inputLines[i]), result=solve(columns(s),budget,use,geom,s,process.env.TOMAR_BOUNDARY==='1',process.env.TOMAR_COUPLED==='1');
  console.log(JSON.stringify({i,shape:s.shape,...result}));
 }
}
