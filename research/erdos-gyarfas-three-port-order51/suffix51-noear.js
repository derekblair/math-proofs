
function choose(A,k,start=0,V=[],out=[]){
 if(!k){out.push(V.slice());return out;}
 for(let j=start;j+k<=A.length;j++){V.push(A[j]);choose(A,k-1,j+1,V,out);V.pop();}return out;
}
const N=51;
let seedCount=0,totalNodes=0,oracle=0,W=null,by=[],halt=false;
const cap=800000; const until=Date.now()+32000;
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
 for(let k=0;k<e2+t+1;k++)l4minus.push(next++);
 const XP=Array.from({length:e2+2},()=>next++);
 if(next!==N)throw {t,next};
 for(let z of pt3)marks.add([...l3plus,...XP][z]);
 const P=[...l3plus,...XP], R=[...l3minus,...l4minus]; let local=0;
 const rem=P.map(v=>(marks.has(v)?2:3)-G[v].length);
 const needs=R.map(v=>3-G[v].length);

 const opt=R.map(u=>P.map((_,j)=>j).filter(j=>rem[j]>0&&!G[u].includes(P[j])&&(!G[u].length||!G[P[j]].length||safe(u,P[j]))));
 const isSafe=(u,v)=>!G[u].length||!G[v].length||safe(u,v);
 function go(todo){
  local++;totalNodes++;
  if(totalNodes>=cap || (totalNodes%1024===0 && Date.now()>=until)){halt=true;return true;}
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
 for(let a of choose([0,1,2,3,4,5],t))for(let b of choose([0,1,2,3,4,5,6,7,8,9,10,11,12,13],3-t)){
 const hiMarks=b.filter(i=>i>=12-e);if(hiMarks.some((v,j)=>v!==12-e+j))continue;const at=sid++; if(at<seedLo||at>=seedHi)continue;
 if(halt||W)break;
 seedCount++; const r=arm(feasible[k],t,a,b); br.seeds++;br.rejectedSeed+=!r.seed;br.nodes+=r.nodes;
 }
 by.push(br); if(halt||W)break;
 }
 printResult({halt,W,seedCount,totalNodes,oracle,by,ms:Date.now()-start});
}

const expected=[[0,0,298,0,7084,160524],[0,1,474,0,11636,244121],[0,2,195,0,4930,95713],[0,3,20,0,520,9326],[1,0,232,0,4868,100106],[1,1,402,0,8079,172500],[1,2,180,0,3465,74479],[1,3,20,0,370,7815],[2,0,880,0,9136,248952],[2,1,1680,0,15742,427649],[2,2,825,0,7263,189264],[2,3,100,0,868,20852],[3,0,910,260,2790,107634],[3,1,1932,552,6082,205582],[3,2,1050,300,3957,108932],[3,3,140,40,642,14119],[4,0,837,558,1866,38387],[4,1,1998,1332,4528,98182],[4,2,1215,810,3709,68119],[4,3,180,120,1262,36692],[5,0,192,128,508,11842],[5,1,522,348,1038,22200],[5,2,360,240,702,11772],[5,3,60,40,156,8694],[6,0,84,42,534,6654],[6,1,264,132,1134,13908],[6,2,210,105,660,22380],[6,3,40,20,1040,95416]];
const [e,t,lo,hi,sl,sh]=process.argv.slice(2).map(Number);
const rec=expected.find(r=>r[0]===e&&r[1]===t);
if(!rec)throw Error("Usage: node suffix51-noear.js e t [lo hi sl sh] for a feasible row.");
for(const m of modes) if(!reps.some(r=>r.join("")===orbit(m)))throw Error("uncovered mode");
function printResult(out){
 console.log(JSON.stringify(out));
 if(out.halt||out.W){process.exitCode=2;return;}
 if(lo===undefined&&hi===undefined&&sl===undefined&&sh===undefined){
 const got=[e,t,out.seedCount,out.by.reduce((a,b)=>a+b.rejectedSeed,0),out.totalNodes,out.oracle];
 if(JSON.stringify(got)!==JSON.stringify(rec))throw Error("row mismatch");
 }
}
row(e,t,lo??0,hi??99,sl??0,sh??Infinity);

