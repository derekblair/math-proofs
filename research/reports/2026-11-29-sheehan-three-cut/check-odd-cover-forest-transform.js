'use strict';
const assert=require('node:assert/strict');
let seed=54123;const rng=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function cycles(n,edges) {
 const a=Array.from({length:n},()=>[]);
 edges.forEach(([u,v],i)=>{if(i>0){a[u].push([v,i]);if(u!==v)a[v].push([u,i]);}});
 const [u,v]=edges[0],out=[];
 if(u===v)return [[1,1<<u]];
 function dfs(x,vm,em){if(x===u){out.push([em,vm]);return;}for(const [y,j] of a[x])if(!(vm>>y&1))dfs(y,vm|1<<y,em|1<<j);}
 dfs(v,1<<v,1);return out;
}
function ds(n){const p=Array.from({length:n},(_,i)=>i);const f=i=>p[i]===i?i:(p[i]=f(p[i]));return [f,(i,j)=>{i=f(i);j=f(j);if(i===j)return false;p[i]=j;return true;}]}
const odd=(es,mask)=>es.reduce((b,[u,v],i)=>mask>>i&1?b^(1<<u)^(1<<v):b,0);
let data={fixtures:0,coefficients:0,forests:0,cyclic:0,cycles:0,loops:0,oddBases:0,weightedCoefficients:0,differentPolynomials:0};
for(let t=0;t<600;t++){
 const n=3+rng(5),all=[];
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)all.push([u,v]);
 for(let i=all.length-1;i>0;i--){const j=rng(i+1);[all[i],all[j]]=[all[j],all[i]];}
 const a=all.slice(0,1+rng(Math.min(n+2,all.length-1))),b=all.slice(a.length,a.length+rng(1+Math.min(8,all.length-a.length)));
 const cc=cycles(n,[...a,...b]), aa=(1<<a.length)-1,N=1<<b.length,arr=new Uint8Array(N),f=Array.from({length:N},()=>new Uint8Array(1<<a.length)),oa=odd(a,aa);data.fixtures++;data.cycles+=cc.length;if(oa)data.oddBases++;
 for(let s=0;s<N;s++){const edges=aa|s<<a.length,oddSet=oa^odd(b,s);
 for(const [em,vm] of cc)if(!(em&~edges)&&!(oddSet&~vm)){arr[s]^=1;f[s][em&aa]^=1;}}
 for(let j=0;j<b.length;j++)for(let s=0;s<N;s++)if(s>>j&1){const v=s^(1<<j);arr[s]^=arr[v];for(let k=0;k<=aa;k++)f[s][k]^=f[v][k];}
 for(let u=0;u<N;u++){
  const [root,join]=ds(n);let forest=true;
  for(let j=0;j<b.length;j++)if(u>>j&1&&!join(...b[j]))forest=false;
  let rhs=0;const g=new Uint8Array(1<<a.length);
  if(forest){data.forests++;const q=a.map(([x,y])=>[root(x),root(y)]),o=odd(q,aa);if(q[0][0]===q[0][1])data.loops++;
   const list=cycles(n,q);for(const [em,vm] of list)if(!(o&~vm)){rhs^=1;g[em]^=1;}
   assert.equal(rhs, Number(o===0)); 
  }else data.cyclic++;
  assert.equal(arr[u],rhs);let terms=0;for(let k=0;k<=aa;k++){assert.equal(f[u][k],g[k]);terms+=g[k];data.weightedCoefficients++;}if(terms>rhs)data.differentPolynomials++;data.coefficients++;
 }
}
console.log(JSON.stringify(data));
