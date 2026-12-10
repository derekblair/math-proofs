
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

const cases=[[0,0,0,40,40,0,1316,44846],[0,0,40,80,40,0,1461,48655],[0,0,80,120,40,0,1403,46895],[0,0,120,160,40,0,1432,47576],[0,0,160,200,40,0,1490,49188],[0,0,200,240,40,0,1548,49814],[0,0,240,280,40,0,1635,52171],[0,0,280,299,19,0,947,29856],[0,1,0,40,40,0,3453,79777],[0,1,40,80,40,0,3968,88746],[0,1,80,120,40,0,1287,36590],[0,1,120,160,40,0,1490,40620],[0,1,160,200,40,0,1316,42720],[0,1,200,240,40,0,1461,45878],[0,1,240,280,40,0,1316,42670],[0,1,280,320,40,0,1461,45903],[0,1,320,360,40,0,1316,42645],[0,1,360,400,40,0,1461,45928],[0,1,400,440,40,0,1316,42620],[0,1,440,474,34,0,1281,39998],[0,2,0,40,40,0,3497,78973],[0,2,40,80,40,0,2645,59603],[0,2,80,120,40,0,1287,34632],[0,2,120,160,40,0,1287,39692],[0,2,160,195,35,0,1137,34957],[0,3,0,20,20,0,1116,26162],[1,0,0,40,40,0,1385,36874],[1,0,40,80,40,0,1557,39974],[1,0,80,120,40,0,1557,39987],[1,0,120,160,40,0,1594,40654],[1,0,160,200,40,0,1766,43830],[1,0,200,232,32,0,1844,42907],[1,1,0,40,40,0,1348,32572],[1,1,40,80,40,0,1557,35937],[1,1,80,120,40,0,1385,33020],[1,1,120,160,40,0,1752,41852],[1,1,160,200,40,0,1961,48127],[1,1,200,240,40,0,1437,35062],[1,1,240,280,40,0,1557,37007],[1,1,280,320,40,0,1385,34743],[1,1,320,360,40,0,1520,37068],[1,1,360,400,40,0,1496,36629],[1,1,400,402,2,0,158,3309],[1,2,0,40,40,0,1405,32404],[1,2,40,80,40,0,1419,32391],[1,2,80,120,40,0,1456,32831],[1,2,120,160,40,0,1583,37296],[1,2,160,180,20,0,674,15808],[1,3,0,20,20,0,692,15095],[2,0,0,40,200,0,2544,66862],[2,0,40,80,200,0,2961,73630],[2,0,80,120,200,0,3210,77540],[2,0,120,160,200,0,3546,82405],[2,0,160,176,80,0,2310,47249],[2,1,0,40,200,0,2560,64999],[2,1,40,80,200,0,2853,69840],[2,1,80,120,200,0,2973,73217],[2,1,120,160,200,0,3144,81362],[2,1,160,200,200,0,3009,73273],[2,1,200,240,200,0,2930,67734],[2,1,240,280,200,0,3135,69053],[2,1,280,320,200,0,2460,60224],[2,1,320,336,80,0,1401,30291],[2,2,0,40,200,0,2644,61906],[2,2,40,80,200,0,2684,62328],[2,2,80,120,200,0,2723,64214],[2,2,120,160,200,0,2690,61811],[2,2,160,165,25,0,399,8358],[2,3,0,20,100,0,1412,29848]];
const [e,t,lo]=process.argv.slice(2).map(Number);
const rec=cases.find(a=>a[0]===e&&a[1]===t&&a[2]===lo);
if(!rec)throw Error("Usage: node suffix53-noear-low.js e t first (first a multiple of 40; e=0,1,2 only).");
const [_,__,next,hi]=rec;
function printResult(out){
 console.log(JSON.stringify(out));
 if(out.halt||out.W){process.exitCode=2;return;}
 const got=[out.seedCount,out.by.reduce((n,r)=>n+r.rejectedSeed,0),out.totalNodes,out.oracle];
 if(JSON.stringify(got)!==JSON.stringify(rec.slice(4)))throw Error("row mismatch");
}
row(e,t,0,[1,1,5][e],next,hi);
