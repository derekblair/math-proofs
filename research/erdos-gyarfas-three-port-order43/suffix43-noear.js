const printResult = value => console.log(JSON.stringify(value));

function choose(A,k,start=0,V=[],out=[]){
 if(!k){out.push(V.slice());return out;}
 for(let j=start;j+k<=A.length;j++){V.push(A[j]);choose(A,k-1,j+1,V,out);V.pop();}return out;
}
const N=43, lengths=[3,7,15];
const bits=Array.from({length:N},(_,i)=>1n<<BigInt(i)); let seedCount=0,totalNodes=0,oracle=0,W=null,by=[],halt=false;
const cap=600000;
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
 for(let k=0;k<e2+t-3;k++)l4minus.push(next++);
 const XP=Array.from({length:e2-2},()=>next++);
 if(next!==N)throw {t,next};
 for(let z of pt3)marks.add([...l3plus,...XP][z]);
 const P=[...l3plus,...XP], R=[...l3minus,...l4minus]; let local=0;
 const rem=P.map(v=>(marks.has(v)?2:3)-G[v].length);
 const needs=R.map(v=>3-G[v].length);
 function go(r,need,start){
  local++;totalNodes++;
  if(totalNodes>=cap){halt=true;return true;}
  if(r===R.length){
   if(rem.some(z=>z!==0))throw rem;
   W={mode,t,pt,pt3,E:E.slice(),marks:[...marks]};return true;
  }
  if(need===0){if(r+1===R.length)return go(r+1,0,0);return go(r+1,needs[r+1],0);}
  if(P.length-start<need)return false;
  for(let i=start;i<P.length&&!halt;i++){
   if(rem[i]===0||!append(R[r],P[i]))continue;
   rem[i]--;if(go(r,need-1,i+1))return true;rem[i]++;pop(R[r],P[i]);
  }
  return false;
 }
 go(0,needs[0],0);
 return {seed:true,nodes:local};
}

const modes=[];
for(let z=0;z<729;z++){
 let q=z,m=[];for(let i=0;i<6;i++){m.push(q%3);q=Math.floor(q/3);}
 if(m.reduce((a,b)=>a+b)<2||m.some((x,i)=>x+m[(i+1)%6]>2))continue;
 modes.push(m);
}
row: for(let e2 of [3,4,5,6]){
 let br={e2,modes:0,seeds:0,rejectedSeed:0,nodes:0};
 for(let mode of modes.filter(m=>m.reduce((a,b)=>a+b)===e2)){
 br.modes++;
 for(let t=0;t<=3;t++){
 if(e2+t<3)continue;
 for(let a of choose([0,1,2,3,4,5],t))for(let b of choose([0,1,2,3,4,5,6,7,8,9],3-t)){
  seedCount++;let r=arm(mode,t,a,b);br.seeds++;br.rejectedSeed+=!r.seed;br.nodes+=r.nodes;
  if(halt||W){by.push(br);break row;}
 }
 }
 }
 by.push(br);
}

if(halt||W||seedCount!==56560||totalNodes!==319900||oracle!==1381537)throw {halt,W,seedCount,totalNodes,oracle,by};
printResult({halt,W,seedCount,totalNodes,oracle,by});
