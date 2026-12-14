
function choose(A,k,start=0,V=[],out=[]){
 if(!k){out.push(V.slice());return out;}
 for(let j=start;j+k<=A.length;j++){V.push(A[j]);choose(A,k-1,j+1,V,out);V.pop();}return out;
}
const N=53;
let seedCount=0,totalNodes=0,oracle=0,W=null,by=[],halt=false;
const cap=20000; const until=Date.now()+8000;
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
 const hiMarks=b.filter(i=>i>=12-e);if(hiMarks.some((v,j)=>v!==12-e+j))continue;const at=sid++; if(at<seedLo||at>=seedHi)continue;
 if(halt||W)break;
 seedCount++; const r=arm(feasible[k],t,a,b); br.seeds++;br.rejectedSeed+=!r.seed;br.nodes+=r.nodes;
 }
 by.push(br); if(halt||W)break;
 }
 printResult({halt,W,seedCount,totalNodes,oracle,by,ms:Date.now()-start});
}

const cases=[[3,0,0,25,175,50,575,21096],[3,0,25,50,175,50,735,24165],[3,0,50,75,175,50,710,23683],[3,0,75,100,175,50,760,24647],[3,0,100,125,175,50,955,28375],[3,0,125,130,35,10,375,9153],[3,1,0,25,175,50,1119,27690],[3,1,25,50,175,50,1494,33858],[3,1,50,75,175,50,983,26583],[3,1,75,100,175,50,1230,30707],[3,1,100,125,175,50,674,19979],[3,1,125,150,175,50,780,21768],[3,1,150,175,175,50,600,19287],[3,1,175,200,175,50,799,22327],[3,1,200,225,175,50,865,23035],[3,1,225,250,175,50,915,23162],[3,1,250,275,175,50,859,21939],[3,1,275,276,7,2,112,1971],[3,2,0,25,175,50,2032,38540],[3,2,25,50,175,50,1293,27976],[3,2,50,75,175,50,1006,23637],[3,2,75,100,175,50,987,23349],[3,2,100,125,175,50,786,18894],[3,2,125,150,175,50,803,19513],[3,3,0,20,140,40,1268,23991],[4,0,0,25,225,150,390,12605],[4,0,25,50,225,150,489,14437],[4,0,50,75,225,150,516,14925],[4,0,75,93,162,108,648,15802],[4,1,0,25,225,150,694,16351],[4,1,25,50,225,150,963,20902],[4,1,50,75,225,150,1009,21670],[4,1,75,100,225,150,668,15709],[4,1,100,125,225,150,819,18133],[4,1,125,150,225,150,891,19077],[4,1,150,175,225,150,446,11750],[4,1,175,200,225,150,513,12768],[4,1,200,222,198,132,417,10732],[4,2,0,25,225,150,2128,44885],[4,2,25,50,225,150,1180,25030],[4,2,50,75,225,150,1580,33857],[4,2,75,100,225,150,1180,25724],[4,2,100,125,225,150,608,13540],[4,2,125,135,90,60,212,4422],[4,3,0,20,180,120,3104,214576]];
const [e,t,lo]=process.argv.slice(2).map(Number);
const rec=cases.find(a=>a[0]===e&&a[1]===t&&a[2]===lo);
if(!rec)throw Error("Usage: node suffix53-noear-mid.js e t first (first a multiple of 25; e=3,4 only).");
const [_,__,next,hi]=rec;
function printResult(out){
 console.log(JSON.stringify(out));
 if(out.halt||out.W){process.exitCode=2;return;}
 const got=[out.seedCount,out.by.reduce((n,r)=>n+r.rejectedSeed,0),out.totalNodes,out.oracle];
 if(JSON.stringify(got)!==JSON.stringify(rec.slice(4)))throw Error("row mismatch");
}
row(e,t,0,[7,9][e-3],next,hi);
