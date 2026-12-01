"use strict";
const seteq=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x));
function lengths(n,edges,terminal){
 const adj=Array.from({length:n},()=>[]);
 for(const [u,v] of edges){adj[u].push(v);adj[v].push(u);}
 const S=new Set();
 for(let a=0;a<n;a++){
  if(terminal&&a!==0)break;
  function dfs(v,mask,len){
   if(terminal&&v===1){S.add(len);return;}
   for(const w of adj[v]){
    if(!terminal&&w===a&&len>=2) S.add(len+1);
    else if((terminal||w>a)&&!(mask&(1<<w)))dfs(w,mask|(1<<w),len+1);
   }
  }
  dfs(a,1<<a,0);
 }
 return S;
}
function ring(n,E,t,mask){
 const id=Array.from({length:n*t},(_,i)=>i), L=[];
 for(let i=0;i<t;i++){
  const bi=i*n+1, aj=((i+1)%t)*n;
  if(mask&(1<<i))L.push([bi,aj]);else id[aj]=bi;
  for(const [x,y] of E)L.push([i*n+x,i*n+y]);
 }
 const links=L.map(([a,b])=>[id[a],id[b]]);
 const U=new Set(links.map(([a,b])=>a<b?a+","+b:b+","+a));
 if(U.size!==links.length||links.some(([a,b])=>a===b))throw Error("not simple");
 return links;
}
let graphs=0,patterns=0,degree_patterns=0,terminal_sums=0;
for(let n=2;n<=5;n++){
 const all=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)all.push([u,v]);
 for(let x=0;x<(1<<all.length);x++){
  const E=all.filter((_,i)=>x&(1<<i));
  const S=lengths(n,E,true), C=lengths(n,E,false);
  const terminalDeg=[0,1].every(v=>E.filter(e=>e.includes(v)).length===2);
  ++graphs;
  let pathSums=new Set([0]);
  for(let t=1;t<=4;t++){
   pathSums=new Set([...pathSums].flatMap(y=>[...S].map(s=>s+y)));
   if(t<3)continue;
   for(let m=0;m<(1<<t);m++){
    const j=m.toString(2).replace(/0/g,"").length;
    const F=ring(n,E,t,m), act=lengths(n*t,F,false), pred=new Set([...C,...[...pathSums].map(y=>y+j)]);
    if(!seteq(act,pred))throw Error("spectrum mismatch "+[n,x,t,m,[...act],[...pred]]);
    if(terminalDeg){
      const D=Array(n*t).fill(0);for(const [u,v] of F){D[u]++;D[v]++;}
      for(let i=0;i<t;i++){
        const bi=i*n+1, aj=((i+1)%t)*n, add=(m&(1<<i))!==0;
        if(add?D[bi]!==3||D[aj]!==3:D[bi]!==4||D[aj]!==0)throw Error("degree mismatch");
      }
      ++degree_patterns;
    }
    ++patterns; terminal_sums+=pathSums.size;
   }  
  }
 }
}
console.log(JSON.stringify({graphs,patterns,degree_patterns,terminal_sums}));
