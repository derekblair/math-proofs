"use strict";
const N=53, bits=Array.from({length:N},(_,i)=>1n<<BigInt(i));
function choose(A,k,start=0,V=[],out=[]){
  if(!k){out.push(V.slice());return out;}
  for(let j=start;j+k<=A.length;j++){V.push(A[j]);choose(A,k-1,j+1,V,out);V.pop();}
  return out;
}
const cap=300000, stat={seeds:0,nodes:0,lookups:0,rows:[],witness:null,capped:false};
function arm(mL,mR,pt,pt3){
  const G=Array.from({length:N},()=>[]), E=[], busy=new Uint8Array(N);
  const makeFrame=()=>({paths:new Map(), distances:new Map()});
  const stack=[makeFrame()];
  function safe(u,v){
    if(!G[u].length||!G[v].length)return true;
    stat.lookups++;
    const frame=stack.at(-1), key=u*N+v;
    if(frame.paths.has(key))return frame.paths.get(key);
    const out=uncached(u,v,frame);
    frame.paths.set(key,out);
    return out;
  }
  function uncached(u,v,frame){
    // Shortest paths in the full prefix are a valid lower bound even after
    // vertices already on the current simple-path branch are removed.
    let dist=frame.distances.get(v);
    if(!dist){
    dist=new Int16Array(N).fill(-1);
    const fifo=new Int16Array(N);
    dist[v]=0;fifo[0]=v;
    for(let at=0,top=1;at<top;at++){
      const x=fifo[at];
      if(dist[x]>=15)continue;
      for(const y of G[x])if(dist[y]<0){dist[y]=dist[x]+1;fifo[top++]=y;}
    }
    frame.distances.set(v,dist);
    }
    if(dist[u]<0)return true;
    if(dist[u]===3||dist[u]===7||dist[u]===15)return false;
    function explore(a,d){
      if(dist[a]<0||d+dist[a]>15)return false;
      if(a===v)return d===3||d===7||d===15;
      if(d>=15)return false;
      busy[a]=1;
      for(const b of G[a])if(!busy[b]&&explore(b,d+1)){busy[a]=0;return true;}
      busy[a]=0;return false;
    }
    return !explore(u,0);
  }
  function append(u,v){
    if(!safe(u,v))return false;
    G[u].push(v);G[v].push(u);E.push([u,v]);stack.push(makeFrame());return true;
  }
  function pop(u,v){if(G[u].pop()!==v||G[v].pop()!==u)throw "undo";E.pop();stack.pop();}
  function fixed(u,v){if(!append(u,v))throw "fixed geometry not legal";}
  for(let i=0;i<6;i++){fixed(i,(i+1)%6);fixed(i,6+i);}
  fixed(6,9);
  let next=12;
  const B=Array.from({length:6},(_,i)=>Array.from({length:i%3===0?1:2},()=>next++));
  const bp=B.filter((_,i)=>i%2===0).flat(), bm=B.filter((_,i)=>i%2===1).flat();
  for(let i=0;i<6;i++)for(const u of B[i])fixed(i+6,u);
  for(let k=0;k<mL;k++)fixed(B[1][k],B[2][k]);
  for(let k=0;k<mR;k++)fixed(B[4][k],B[5][k]);
  const P=[],L=[],Y=[],X=[],marks=new Set(pt.map(i=>bp[i]));
  function fill(V,L){for(const v of V){
    const d=marks.has(v)?2:3;
    while(G[v].length<d){const z=next++;L.push(z);fixed(v,z);}
  }}
  fill(bm,P);fill(bp,L);
  const t=pt.length,e=mL+mR;
  if(P.length!==10-e||L.length!==10-e-t)throw "layer sizes";
  for(let k=0;k<e+6;k++)X.push(next++);
  const dst=[...P,...X];
  for(let k=0;k<e+5+t;k++)Y.push(next++);
  if(next!==N)throw "bad size";
  for(const j of pt3)marks.add(dst[j]);
  const src=[...L,...Y];
  const rem=dst.map(v=>(marks.has(v)?2:3)-G[v].length);
  const need=src.map(v=>3-G[v].length);
  if(rem.some(x=>x<0)||need.some(x=>x<0)||rem.reduce((x,y)=>x+y,0)!==need.reduce((x,y)=>x+y,0))throw "degree";
  const todo=src.map((_,i)=>i);
  const opt=src.map((u,i)=>dst.map((v,j)=>j).filter(j=>rem[j]>0&&!G[u].includes(dst[j])&&safe(u,dst[j])));
  const bin=(n,k)=>k<0||n<k?0:k===0?1:k===1?n:k===2?n*(n-1)/2:n*(n-1)*(n-2)/6;
  function dfs(todo){
    if(++stat.nodes>=cap){stat.capped=true;return true;}
    if(!todo.length){
      if(rem.some(v=>v!==0))throw "incomplete";
      stat.witness={mL,mR,pt,pt3,marks:[...marks],E:E.slice()};return true;
    }
    let p=-1, score=Infinity, allowed=null;
    for(const i of todo){
      const base=opt[i].filter(j=>rem[j]);
      if(base.length<need[i])return false;
      // Re-evaluating the path test for the narrower choices never discards
      // possible completions: a forbidden existing path persists.
      const avail=base.filter(j=>safe(src[i],dst[j]));
      const cnt=bin(avail.length,need[i]);
      if(!cnt)return false;
      if(cnt<score){score=cnt;p=i;allowed=avail;}
      if(score===1)break;
    }
    const next=todo.filter(i=>i!==p);
    function chooseRow(l,n,mask){
      if(!n)return dfs(next);
      for(let j=l;j<=allowed.length-n;j++){
        const id=allowed[j],u=src[p],v=dst[id];
        const earlierUnused=X.some(x=>x<v && !G[x].length && marks.has(x)===marks.has(v));
        if(id>=P.length&&!G[v].length&&earlierUnused)continue;
        if(!rem[id]||!append(u,v))continue;
        rem[id]--;if(chooseRow(j+1,n-1,mask|(1<<id)))return true;rem[id]++;pop(u,v);
      }
      return false;
    }
    return chooseRow(0,need[p],0);
  }
  return dfs(todo);
}
const parsed=process.argv.slice(2).map(Number);
const cases=parsed.length>=2?[parsed.slice(0,2)]:[[0,0],[0,1],[1,0],[0,2],[1,1],[2,0],[1,2],[2,1],[2,2]];
outer: for(const [mL,mR] of cases)for(let t=0;t<=3;t++){
  if(parsed.length>=3&&parsed[2]!==t)continue;
  let ordinal=0;
  const first=parsed[3]??0, past=parsed[4]??Infinity;
  if(![0,1,2,3,4].includes(mL+mR))throw "only e2=0..4";
  const prev={seeds:stat.seeds,nodes:stat.nodes,lookups:stat.lookups};
  for(const r of choose([0,1,2,3,4],t))for(const s of choose([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],3-t)){
    const high=s.filter(i=>i>=10-mL-mR);
    if(high.some((v,i)=>v!==10-mL-mR+i))continue;
    const index=ordinal++; if(index<first||index>=past)continue;
    ++stat.seeds;
    if(arm(mL,mR,r,s))break outer;
  }
  stat.rows.push({mL,mR,t,ordinal,first,past:Math.min(past,ordinal),...Object.fromEntries(Object.entries(prev).map(([k,v])=>[k,stat[k]-v]))});
}
console.log(JSON.stringify(stat));
if(stat.witness||stat.capped)process.exitCode=1;
