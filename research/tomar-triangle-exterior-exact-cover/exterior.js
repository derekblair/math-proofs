"use strict";
const fs=require("node:fs");
const pars=process.argv.slice(2);
const input=pars[0], start=Number(pars[1]??0), count=Number(pars[2]??1), budget=Number(pars[3]??100000);
if(!input||![start,count,budget].every(Number.isSafeInteger)||start<0||count<1||budget<1)throw Error("usage: node exterior.js reps.jsonl [start [count [nodeBudget]]]");
const inputLines=fs.readFileSync(input,"utf8").trimEnd().split("\n");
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
 return {R,data,n:index.size};
}
function solve(model,limit) {
 const {R,n,data}=model;
 const cols=Array.from({length:n},()=>[]);
 for(const [i,row] of R.entries())for(const j of row)cols[j].push(i);
 const active=new Uint8Array(R.length).fill(1), covered=new Uint8Array(n);
 const sizes=Int16Array.from(cols,c=>c.length);
 let nodes=0, end=false, solution=null;
 function run(d,chosen) {
  if(++nodes>limit){end=true;return;}
  if(d===n){solution=chosen.slice();return;}
  let j=-1,m=32767;
  for(let k=0;k<n;k++)if(!covered[k]&&sizes[k]<m){j=k;m=sizes[k];if(m===0)return;}
  if(j<0)throw Error("no next column");
  for(const r of cols[j])if(active[r]){
   const off=[];
   for(const k of R[r]){
    if(covered[k])throw Error("row intersects covered column");
    covered[k]=1;
    for(const x of cols[k])if(active[x]){
     active[x]=0;off.push(x);for(const y of R[x])sizes[y]--;
    }
   }
   chosen.push(r);run(d+R[r].length,chosen);chosen.pop();
   for(const x of off){active[x]=1;for(const y of R[x])sizes[y]++;}
   for(const k of R[r])covered[k]=0;
   if(solution||end)return;
  }
 }
 run(0,[]);
 if(solution){
  const cov=new Set();
  for(const r of solution)for(const c of R[r]){
   if(cov.has(c))throw Error("repeat cover column");cov.add(c);
  }
  if(cov.size!==n||solution.length!==56||solution.filter(x=>data[x].kind==="1111").length!==8)throw Error("cover size");
 }
 return {nodes:Math.min(nodes,limit),status:solution?"exterior":(end?"budget":"none"),lines:solution?.map(i=>data[i])};
}
for(let i=start;i<Math.min(start+count,inputLines.length);i++){
 const s=JSON.parse(inputLines[i]); const res=solve(columns(s),budget);
 console.log(JSON.stringify({i,shape:s.shape,...res}));
}
