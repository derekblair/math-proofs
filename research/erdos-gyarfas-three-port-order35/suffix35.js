"use strict";
const N=35, bits=Array.from({length:N},(_,i)=>1n<<BigInt(i));
function choose(A,k,start=0,V=[],out=[]){
  if(!k){out.push(V.slice());return out;}
  for(let j=start;j+k<=A.length;j++){V.push(A[j]);choose(A,k-1,j+1,V,out);V.pop();}
  return out;
}
const cap=2000000, stat={seeds:0,nodes:0,lookups:0,rows:[],witness:null,capped:false};
function arm(t,pt,pt3,witnessPrefix){
  const G=Array.from({length:N},()=>[]), E=[];
  function safe(u,v){
    stat.lookups++;
    function explore(a,d,U){
      if(a===v)return d===3||d===7;
      if(d>=7)return false;
      for(const b of G[a])if(!(U&bits[b]))if(explore(b,d+1,U|bits[b]))return true;
      return false;
    }
    return !explore(u,0,bits[u]);
  }
  function append(u,v){
    if(!safe(u,v))return false;
    G[u].push(v);G[v].push(u);E.push([u,v]);return true;
  }
  function pop(u,v){if(G[u].pop()!==v||G[v].pop()!==u)throw "undo";E.pop();}
  function fixed(u,v){if(!append(u,v))throw "fixed geometry not legal";}
  for(let i=0;i<6;i++){fixed(i,(i+1)%6);fixed(i,6+i);}
  fixed(6,9);
  let next=12;
  const B=Array.from({length:6},(_,i)=>Array.from({length:i%3===0?1:2},()=>next++));
  const bp=B.filter((_,i)=>i%2===0).flat(), bm=B.filter((_,i)=>i%2===1).flat();
  if(B[0][0]!==bp[0]||!pt.includes(0))throw "missing fixed port";
  for(let i=0;i<6;i++)for(const u of B[i])fixed(i+6,u);
  for(const i of [1,4])for(let k=0;k<2;k++)fixed(B[i][k],B[i+1][k]);
  const P=[],L=[],Y=[],marks=new Set(pt.map(i=>bp[i]));
  function fill(V,L){for(const v of V){
    const d=marks.has(v)?2:3;
    while(G[v].length<d){const z=next++;L.push(z);fixed(v,z);}
  }}
  fill(bm,P);fill(bp,L);
  const z0=L[0];
  if(P.length!==6||L.length!==6-t||G[z0][0]!==B[0][0])throw "layer sizes";
  const x=next++;
  const dst=[...P,x];
  for(let k=0;k<t;k++)Y.push(next++);
  if(next!==N)throw "bad size";
  for(const j of pt3)marks.add(dst[j]);  // Includes x as a superset of legal cases.
  fixed(z0,x);
  const src=[...L,...Y];
  const rem=dst.map(v=>(marks.has(v)?2:3)-G[v].length);
  const need=src.map(v=>3-G[v].length);
  if(rem.some(x=>x<0)||need.some(x=>x<0)||rem.reduce((x,y)=>x+y,0)!==need.reduce((x,y)=>x+y,0))throw "degree";
  function dfs(i,left,start){
    if(++stat.nodes>=cap){stat.capped=true;return true;}
    if(i===src.length){
      if(rem.some(v=>v!==0))throw "incomplete";
      stat.witness={t,pt,pt3,marks:[...marks],E:E.slice(),prefix:witnessPrefix};return true;
    }
    if(!left)return dfs(i+1,need[i+1]??0,0);
    if(dst.length-start<left)return false;
    for(let j=start;j<dst.length;j++){
      const u=src[i],v=dst[j];
      if(!rem[j]||G[u].includes(v)||!append(u,v))continue;
      rem[j]--;if(dfs(i,left-1,j+1))return true;rem[j]++;pop(u,v);
    }
    return false;
  }
  return dfs(0,need[0],0);
}
outer: for(let t=1;t<=3;t++){
  const prev={seeds:stat.seeds,nodes:stat.nodes,lookups:stat.lookups};
  for(const r of choose([1,2,3,4],t-1))for(const s of choose([0,1,2,3,4,5,6],3-t)){
    ++stat.seeds;
    if(arm(t,[0,...r],s,stat.seeds))break outer;
  }
  stat.rows.push({t,...Object.fromEntries(Object.entries(prev).map(([k,v])=>[k,stat[k]-v]))});
}
console.log(JSON.stringify(stat));
if(stat.witness||stat.capped)process.exitCode=1;
