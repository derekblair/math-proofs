"use strict";
const assert=require("node:assert/strict");
const I=n=>Array.from({length:n},(_,i)=>i);
const pairs=(n,f)=>I(n).flatMap(i=>I(n).filter(j=>j>i&&f(i,j)).map(j=>[i,j]));
const prism=n=>[2*n,pairs(2*n,(i,j)=>j-i===n||((i<n)===(j<n)&&(j-i===1||j-i===n-1)))];
const specs={K4:[4,pairs(4,()=>true)],K33:[6,pairs(6,(i,j)=>i<3&&j>=3)],trianglePrism:prism(3),cube:prism(4),fivePrism:prism(5),Petersen:[10,pairs(10,(i,j)=>j-i===5||j<5&&[1,4].includes(j-i)||i>=5&&[2,3].includes(j-i))]};
const known=new Set(["t1:3:3","b1:4:4","b2:4:4"]);
function desc(n,E){
 const G=I(n).map(()=>new Set());
 for(const [a,b] of E){G[a].add(b);G[b].add(a);}
 const Q=I(n).filter(v=>G[v].size===1);
 for(let i=0;i<Q.length;i++){
  const a=Q[i];if(!G[a].size)continue;
  const [b]=G[a];G[a].delete(b);G[b].delete(a);if(G[b].size===1)Q.push(b);
 }
 const [a,b,...rest]=I(n).filter(v=>G[v].size===3);assert(a!==undefined&&b!==undefined&&!rest.length);
 const W=new Set(),walk=[];
 for(const x of [a,b])for(const y of G[x]){
  if(W.has(x*n+y))continue;
  let u=x,v=y,s=1;W.add(u*n+v);W.add(v*n+u);
  while(G[v].size===2){const [d]=[...G[v]].filter(w=>w!==u);u=v;v=d;s++;W.add(u*n+v);W.add(v*n+u);}
  assert(v===a||v===b);
  walk.push([x,v,s]);
 }
 if(walk.every(([x,y])=>x!==y))return 't'+walk.map(w=>w[2]).sort((x,y)=>x-y).join(":");
 return 'b'+walk.find(([x,y])=>x!==y)[2]+":"+walk.filter(([x,y])=>x===y).map(w=>w[2]).sort((a,b)=>a-b).join(":");
}
function bestTree(n,E){
 let best=null,trees=0;
 for(let mask=0;mask<2**E.length;mask++){
  const T=E.filter((_,i)=>mask>>i&1); if(T.length!==n-1)continue;
  const C=I(n);let yes=true;
  for(const [u,v] of T){
   if(C[u]===C[v]){yes=false;break;}
   const a=C[u],b=C[v];for(let i=0;i<n;i++)if(C[i]===b)C[i]=a;
  }
  if(!yes)continue;trees++;
  const no=E.filter((_,i)=>!(mask>>i&1)),rows={};
  for(let i=0;i<no.length;i++)for(let j=i+1;j<no.length;j++){
   const s=desc(n,[...T,no[i],no[j]]); rows[s]=(rows[s]??0)+1;
  }
  const ks=Object.keys(rows).sort();
  const score=100*ks.filter(x=>!known.has(x)).length+ks.length,secondary=ks.filter(x=>!known.has(x)).join(",");
  if(!best||score<best.score||score===best.score&&secondary<best.secondary)best={score,secondary,rows,T,no};
 }
 return{trees,...best};
}
for(const [name,[n,E]] of Object.entries(specs))console.log(JSON.stringify({name,...bestTree(n,E)}));
