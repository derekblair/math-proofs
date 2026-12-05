
function choose(A,k,start=0,V=[],out=[]){
 if(!k){out.push(V.slice());return out;}
 for(let j=start;j+k<=A.length;j++){V.push(A[j]);choose(A,k-1,j+1,V,out);V.pop();}return out;
}
const N=53;
let seedCount=0,totalNodes=0,oracle=0,W=null,by=[],halt=false;
const cap=20000; const until=Date.now()+22000;
function arm(mode,t,pt,pt3){
 const G=Array.from({length:N},()=>[]), E=[], visited=new Uint8Array(N);
 function safe(u,v){
  oracle++;
  function find(a,d){
   if(a===v)return d===3||d===7||d===15;
   if(d===15)return false;
   let row=G[a];
   for(let j=0;j<row.length;j++){const b=row[j];if(visited[b])continue;visited[b]=1;
    const r=find(b,d+1); visited[b]=0; if(r)return true;
   }
   return false;
  }
  visited[u]=1;const r=find(u,0);visited[u]=0;return !r;
 }
 function append(u,v){if(G[u].includes(v)||(G[u].length&&G[v].length&&!safe(u,v)))return false;G[u].push(v);G[v].push(u);E.push([u,v]);return true;}
 function pop(u,v){G[u].pop();G[v].pop();E.pop();}
 for(let i=0;i<6;i++)if(!append(i,(i+1)%6)||!append(i,6+i))return {seed:false,nodes:0};
 let next=12, B=Array.from({length:6},(_,i)=>Array.from({length:2},()=>next++));
 let plus=B.filter((_,i)=>i%2===0).flat(), minus=B.filter((_,i)=>i%2===1).flat();
 for(let i=0;i<6;i++)for(let u of B[i])if(!append(i+6,u))return {seed:false,nodes:0};
  const e2=mode.reduce((a,b)=>a+b);
 for(let i=0;i<6;i++)for(let k=0;k<mode[i];k++)if(!append(B[i][mode[(i+5)%6]+k],B[(i+1)%6][k]))return {seed:false,nodes:0};
 const l3plus=[],l3minus=[],l4minus=[], marks=new Set(pt.map(i=>plus[i]));
 function fill(V,L){for(let v of V){let d=marks.has(v)?2:3;while(G[v].length<d){let z=next++;L.push(z);if(!append(v,z))throw "tree addition";}}}
 fill(minus,l3plus);fill(plus,l3minus);
 if(l3plus.length!==12-e2||l3minus.length!==12-t-e2)throw {t,l3plus,l3minus};
 for(let k=0;k<e2+t+2;k++)l4minus.push(next++);
 const XP=Array.from({length:e2+3},()=>next++);
 if(next!==N)throw {t,next};
 for(let z of pt3)marks.add([...l3plus,...XP][z]);
 const P=[...l3plus,...XP], R=[...l3minus,...l4minus]; let local=0;
 const rem=P.map(v=>(marks.has(v)?2:3)-G[v].length);
 const needs=R.map(v=>3-G[v].length);

 const opt=R.map(u=>P.map((_,j)=>j).filter(j=>rem[j]>0&&!G[u].includes(P[j])&&(!G[u].length||!G[P[j]].length||safe(u,P[j]))));
 const isSafe=(u,v)=>!G[u].length||!G[v].length||safe(u,v);
 function go(todo){
  local++;totalNodes++;
  if(totalNodes>=cap || (totalNodes%64===0 && Date.now()>=until)){halt=true;return true;}
  if(!todo.length){
   if(rem.some(z=>z!==0))throw rem;
   W={mode,t,pt,pt3,E:E.slice(),marks:[...marks]};return true;
  }
  let r=-1, allowed=null, score=Infinity;
  for(let i of todo){
   const base=opt[i].filter(j=>rem[j]>0);
   if(base.length<needs[i])return false;
   const avail=base.filter(j=>isSafe(R[i],P[j])), n=avail.length,k=needs[i];
   if(n<k)return false;
   const c=k===1?n:k===2?n*(n-1)/2:n*(n-1)*(n-2)/6;
   if(c<score){score=c;r=i;allowed=avail;}
   if(c===1)break;
  }
  const rest=todo.filter(i=>i!==r);
  function row(at,k){
   if(!k)return go(rest);
   for(let a=at;a<=allowed.length-k;a++){
    const j=allowed[a],u=R[r],v=P[j];
    if(j>=l3plus.length&&!G[v].length&&XP.some(w=>w<v&&!G[w].length&&marks.has(w)===marks.has(v)))continue;
    if(rem[j]<=0||!append(u,v))continue;
    rem[j]--;
    if(row(a+1,k-1))return true;
    rem[j]++;pop(u,v);
   }
   return false;
  }
  return row(0,needs[r]);
 }
 go(R.map((_,i)=>i));
 return {seed:true,nodes:local};
}

const modes=[];
for(let z=0;z<729;z++){
 let q=z,m=[];for(let i=0;i<6;i++){m.push(q%3);q=Math.floor(q/3);}
 if(m.some((x,i)=>x+m[(i+1)%6]>2))continue;
 modes.push(m);
}

function orbit(m) {
 const a=[];
 for(let k of [0,2,4]) {
  a.push(m.map((_,i)=>m[(i+k)%6]).join(""));
  a.push(m.map((_,i)=>m[(k-i+11)%6]).join(""));
 }
 return a.sort()[0];
}
const reps=modes.filter(m=>m.join("")===orbit(m));
function row(e,t,lo,hi,seedLo=0,seedHi=Infinity){
 const start=Date.now(), feasible=reps.filter(m=>m.reduce((a,b)=>a+b)===e);
 for(let k=lo;k<Math.min(hi,feasible.length);k++){
 let br={e2:e,t,k,m:feasible[k].join(""),seeds:0,rejectedSeed:0,nodes:0};
 let sid=0;
 for(let a of choose([0,1,2,3,4,5],t))for(let b of choose([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],3-t)){
 const hiMarks=b.filter(i=>i>=12-e);if(hiMarks.some((v,j)=>v!==12-e+j))continue;if(feasible[k].join("")==="020202"&&canon53(a,b)!==a.join(",")+"/"+b.join(","))continue;const at=sid++; if(at<seedLo||at>=seedHi)continue;
 if(halt||W)break;
 seedCount++; const r=arm(feasible[k],t,a,b); br.seeds++;br.rejectedSeed+=!r.seed;br.nodes+=r.nodes;
 }
 by.push(br); if(halt||W)break;
 }
 printResult({halt,W,seedCount,totalNodes,oracle,by,ms:Date.now()-start});
}

function canon53(a,b){
 const sorted=x=>x.slice().sort((u,v)=>u-v);
 const key=(A,B)=>sorted(A).join(",")+"/"+sorted(B).join(",");
 const int=b.filter(i=>i<6), ext=b.length-int.length; let best=null;
 for(let k=0;k<3;k++)for(let mask=0;mask<8;mask++){
  const A=a.map(i=>2*((Math.floor(i/2)+k)%3)+((i%2)^((mask>>Math.floor(i/2))&1)));
  const B=int.map(i=>2*((Math.floor(i/2)+k)%3)+((i%2)^((mask>>((Math.floor(i/2)+1)%3))&1)));
  for(let j=0;j<ext;j++)B.push(6+j);
  const s=key(A,B); if(best===null||s<best)best=s;
 }
 return best;
}
function check53(){
 const E=[];
 for(let i=0;i<6;i++){E.push([i,(i+1)%6],[i,6+i]);for(let j=0;j<2;j++){
  const b=12+2*i+j;E.push([6+i,b],[b,24+2*i+j]);if(i%2)E.push([b,12+2*((i+1)%6)+j]);
 }}
 const ekey=([a,b])=>Math.min(a,b)+":"+Math.max(a,b), S=new Set(E.map(ekey)); let tested=0;
 for(let k=0;k<3;k++)for(let mask=0;mask<8;mask++){
  const f=x=>{if(x<12){const b=x-x%6;return b+(x%6+2*k)%6;}
   const b=x<24?12:24,i=Math.floor((x-b)/2),j=x%2,p=(i%2?(i+1)%6:i)/2;
   return b+2*((i+2*k)%6)+(j^((mask>>p)&1));
  };
  if(new Set(Array.from({length:36},(_,i)=>f(i))).size!==36)throw Error("not permutation");
  for(const [a,b] of E){if(!S.has(ekey([f(a),f(b)])))throw Error("not automorphism");tested++;}
 }
 const out=[];
 for(let t=0;t<=3;t++){
  let raw=0,count=0, C=new Set(),U=new Set();
  for(let a of choose([0,1,2,3,4,5],t))for(let b of choose(Array.from({length:15},(_,i)=>i),3-t)){
   raw++;const c=canon53(a,b),k=a.join(",")+"/"+b.join(",");U.add(c);
   if(c===k){count++;C.add(k);}
  }
  if([...U].some(c=>!C.has(c))||C.size!==count||U.size!==C.size)throw Error("orbital coverage");
  out.push({t,raw,count});
 }
 return {tested,out};
}

const cases=[[5,0,-1,0,10,30,20,59,1386],[5,0,-1,10,20,30,20,86,1794],[5,0,-1,20,30,30,20,93,1898],[5,0,-1,30,40,30,20,111,2170],[5,0,-1,40,50,30,20,111,2170],[5,0,-1,50,60,30,20,145,2682],[5,0,-1,60,64,12,8,118,1972],[5,1,-1,0,10,30,20,59,1246],[5,1,-1,10,20,30,20,68,1372],[5,1,-1,20,30,30,20,111,1976],[5,1,-1,30,40,30,20,59,1246],[5,1,-1,40,50,30,20,68,1372],[5,1,-1,50,60,30,20,111,1948],[5,1,-1,60,70,30,20,59,1064],[5,1,-1,70,80,30,20,77,1232],[5,1,-1,80,90,30,20,102,1482],[5,1,-1,90,100,30,20,68,1276],[5,1,-1,100,110,30,20,68,1276],[5,1,-1,110,120,30,20,102,1706],[5,1,-1,120,130,30,20,68,1372],[5,1,-1,130,140,30,20,68,1372],[5,1,-1,140,150,30,20,102,1850],[5,1,-1,150,160,30,20,68,1372],[5,1,-1,160,170,30,20,77,1498],[5,1,-1,170,174,12,8,63,1052],[5,2,-1,0,10,30,20,107,4320],[5,2,-1,10,20,30,20,59,956],[5,2,-1,20,30,30,20,83,2750],[5,2,-1,30,40,30,20,140,6196],[5,2,-1,40,50,30,20,59,940],[5,2,-1,50,60,30,20,75,2176],[5,2,-1,60,70,30,20,115,4998],[5,2,-1,70,80,30,20,92,2712],[5,2,-1,80,90,30,20,59,924],[5,2,-1,90,100,30,20,59,956],[5,2,-1,100,110,30,20,59,1028],[5,2,-1,110,120,30,20,116,4610],[5,3,-1,0,10,30,20,458,50191],[5,3,-1,10,20,30,20,230,23977],[6,0,0,0,20,20,20,0,100],[6,0,0,20,40,20,20,0,100],[6,0,0,40,42,2,2,0,10],[6,0,1,0,1,1,0,5,95],[6,0,1,1,2,1,0,5,95],[6,0,1,2,3,1,0,15,223],[6,0,1,3,4,1,0,5,95],[6,0,1,4,5,1,0,15,223],[6,0,1,5,6,1,0,34,461],[6,0,1,6,7,1,0,55,715],[6,1,0,0,20,20,20,0,100],[6,1,0,20,40,20,20,0,100],[6,1,0,40,60,20,20,0,100],[6,1,0,60,80,20,20,0,100],[6,1,0,80,100,20,20,0,100],[6,1,0,100,120,20,20,0,100],[6,1,0,120,132,12,12,0,60],[6,1,1,0,1,1,0,5,77],[6,1,1,1,2,1,0,5,77],[6,1,1,2,3,1,0,5,77],[6,1,1,3,4,1,0,5,77],[6,1,1,4,5,1,0,15,177],[6,1,1,5,6,1,0,5,77],[6,1,1,6,7,1,0,5,77],[6,1,1,7,8,1,0,5,77],[6,1,1,8,9,1,0,15,177],[6,1,1,9,10,1,0,5,77],[6,1,1,10,11,1,0,15,177],[6,1,1,11,12,1,0,15,177],[6,1,1,12,13,1,0,34,365],[6,2,0,0,20,20,20,0,100],[6,2,0,20,40,20,20,0,100],[6,2,0,40,60,20,20,0,100],[6,2,0,60,80,20,20,0,100],[6,2,0,80,100,20,20,0,100],[6,2,0,100,105,5,5,0,25],[6,2,1,0,1,1,0,13,1109],[6,2,1,1,2,1,0,13,1117],[6,2,1,2,3,1,0,13,1150],[6,2,1,3,4,1,0,55,5548],[6,2,1,4,5,1,0,13,1150],[6,2,1,5,6,1,0,13,1113],[6,2,1,6,7,1,0,13,1117],[6,2,1,7,8,1,0,13,1150],[6,2,1,8,9,1,0,13,1109],[6,2,1,9,10,1,0,55,5548],[6,3,0,0,20,20,20,0,100],[6,3,1,0,1,1,0,369,40535],[6,3,1,1,2,1,0,369,40407],[6,3,1,2,3,1,0,353,38671]];
const [e,t,k,lo]=process.argv.slice(2).map(Number);
if(e===0){console.log(JSON.stringify(check53()));process.exit(0);}
const rec=cases.find(a=>a[0]===e&&a[1]===t&&a[2]===k&&a[3]===lo);
if(!rec)throw Error("Usage: node suffix53-noear-high.js e t modeIndex first; modeIndex=-1 for e=5, 0 or 1 for e=6. Use e=0 for orbit control.");
function printResult(out){
 console.log(JSON.stringify(out));
 if(out.halt||out.W){process.exitCode=2;return;}
 const got=[out.seedCount,out.by.reduce((n,r)=>n+r.rejectedSeed,0),out.totalNodes,out.oracle];
 if(JSON.stringify(got)!==JSON.stringify(rec.slice(5)))throw Error("row mismatch");
}
row(e,t,k<0?0:k,k<0?3:k+1,lo,rec[4]);

