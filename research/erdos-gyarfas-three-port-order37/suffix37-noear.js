"use strict";
const N=37, bits=Array.from({length:N},(_,i)=>1n<<BigInt(i));
function choose(A,k,start=0,V=[],out=[]){
  if(!k){out.push(V.slice());return out;}
  for(let j=start;j+k<=A.length;j++){V.push(A[j]);choose(A,k-1,j+1,V,out);V.pop();}
  return out;
}
const cap=2000000, stat={seeds:0,prefixRejected:0,nodes:0,lookups:0,rows:[],witness:null,capped:false};
function arm(pattern,pt,pt3){
  const e=pattern.reduce((a,b)=>a+b,0);
  const len=e===5?[3,7]:[3,7,15];
  const G=Array.from({length:N},()=>[]), E=[];
  function safe(u,v){
    stat.lookups++;
    function explore(a,d,U){
      if(a===v)return len.includes(d);
      if(d>=len.at(-1))return false;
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
  let next=12;
  const B=Array.from({length:6},(_,i)=>Array.from({length:2},()=>next++));
  const bp=B.filter((_,i)=>i%2===0).flat(), bm=B.filter((_,i)=>i%2===1).flat();
  for(let i=0;i<6;i++)for(const u of B[i])fixed(i+6,u);
  const used=Array(6).fill(0);
  for(let i=0;i<6;i++)for(let k=0;k<pattern[i];k++){
    const j=(i+1)%6,u=B[i][used[i]++],v=B[j][used[j]++];
    if(u===undefined||v===undefined)throw "not a matching";
    if(!append(u,v)){stat.prefixRejected++;return false;}
  }
  const P=[],L=[],Y=[],X=[],marks=new Set(pt.map(i=>bp[i]));
  function fill(V,L){for(const v of V){
    const d=marks.has(v)?2:3;
    while(G[v].length<d){const z=next++;L.push(z);fixed(v,z);}
  }}
  fill(bm,P);fill(bp,L);
  const t=pt.length;
  if(P.length!==12-e||L.length!==12-e-t)throw "layer sizes";
  for(let k=0;k<e-5;k++)X.push(next++);
  const dst=[...P,...X];
  for(let k=0;k<e-6+t;k++)Y.push(next++);
  if(next!==N)throw "bad size";
  for(const j of pt3)marks.add(dst[j]);
  const src=[...L,...Y];
  const rem=dst.map(v=>(marks.has(v)?2:3)-G[v].length);
  const need=src.map(v=>3-G[v].length);
  if(rem.some(x=>x<0)||need.some(x=>x<0)||rem.reduce((x,y)=>x+y,0)!==need.reduce((x,y)=>x+y,0))throw "degree";
  function dfs(i,left,start){
    if(++stat.nodes>=cap){stat.capped=true;return true;}
    if(i===src.length){
      if(rem.some(v=>v!==0))throw "incomplete";
      stat.witness={pattern,pt,pt3,marks:[...marks],E:E.slice()};return true;
    }
    if(!left)return dfs(i+1,need[i+1]??0,0);
    if(dst.length-start<left)return false;
    // Safe feasibility checks: each row still needs that many distinct destinations.
    for(let j=start;j<dst.length;j++){
      const u=src[i],v=dst[j];
      if(!rem[j]||G[u].includes(v)||!append(u,v))continue;
      rem[j]--;if(dfs(i,left-1,j+1))return true;rem[j]++;pop(u,v);
    }
    return false;
  }
  return dfs(0,need[0],0);
}

function patterns(e){
 const ret=[];
 function run(a,z){
   if(a.length===6){
     if(!z&&a[0]+a[5]<=2)ret.push(a);
     return;
   }
   for(let j=0;j<=Math.min(2-(a.at(-1)??0),z);j++)run([...a,j],z-j);
 }
 run([],e);
 return ret;
}
const wanted=process.argv.length>2?Number(process.argv[2]):0;
outer: for(const e of [5,6]){
  if(wanted&&e!==wanted)continue;
  const pp=patterns(e);
  if(pp.length!==(e===5?18:3))throw "pattern roster";
  for(const pattern of pp){
    const prev={seeds:stat.seeds,prefixRejected:stat.prefixRejected,nodes:stat.nodes,lookups:stat.lookups};
    for(let t=Math.max(0,6-e);t<=3;t++){
      for(const r of choose([0,1,2,3,4,5],t))for(const s of choose([0,1,2,3,4,5,6],3-t)){
        ++stat.seeds;
        if(arm(pattern,r,s))break outer;
      }
    }
    stat.rows.push({e,pattern,...Object.fromEntries(Object.entries(prev).map(([k,v])=>[k,stat[k]-v]))});
  }
}
console.log(JSON.stringify(stat));
if(stat.witness||stat.capped)process.exitCode=1;
