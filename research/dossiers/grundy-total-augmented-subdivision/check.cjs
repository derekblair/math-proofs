'use strict';
const assert=(x)=>{if(!x)throw Error('assertion failed')};
let cases=0,states=0,c4free=0,tight=0;
for(let t=2;t<=5;t++){
 const E=[]; for(let i=0;i<t;i++)for(let j=i+1;j<t;j++)E.push([i,j]);
 const max=1<<E.length;
 for(let h=1;h<max;h++){
  const H=E.filter((_,i)=>h>>i&1);
  let reached=1,old;
  do{old=reached;for(const [u,v] of H)if(reached & ((1<<u)|(1<<v)))reached|=(1<<u)|(1<<v)}while(reached!==old);
  if(reached!==(1<<t)-1)continue;
  const js=t<5?Array.from({length:max},(_,j)=>j):[...new Set([0,max-1,h,max-1-h,...E.map((_,i)=>1<<i),((h*947)^131)&(max-1)])];
  for(const j of js){
   const a=Array(t+H.length).fill(0),edge=(u,v)=>{a[u]|=1<<v;a[v]|=1<<u};
   H.forEach(([u,v],i)=>{edge(u,t+i);edge(v,t+i)});E.forEach(([u,v],i)=>{if(j>>i&1)edge(u,v)});
   let free=true;
   for(let u=0;u<a.length;u++)for(let v=0;v<u;v++){const b=a[u]&a[v];if(b&(b-1))free=false}
   c4free+=free;
   if(h===max-1){
    const deg=Array(t).fill(0);E.forEach(([u,v],i)=>{if(j>>i&1){deg[u]++;deg[v]++}});
    assert(free===deg.every(d=>d<=1));tight+=free;
   }
   const memo=new Map();
   function f(s){if(memo.has(s))return memo.get(s);let m=0;for(const b of a)if((s|b)!==s)m=Math.max(m,1+f(s|b));memo.set(s,m);return m}
   assert(f(0)===2*t-2);cases++;states+=memo.size;
  }
 }
}
console.log(JSON.stringify({cases,states,c4free,tight}));
