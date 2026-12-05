'use strict';
const assert=require('node:assert/strict');
let seed=0x9172f43, rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
const ek=(a,b)=>a<b?a+','+b:b+','+a;
function walk(n,eds,s,t,mode){
 const g=Array.from({length:n},()=>[]);eds.forEach(([a,b],i)=>{g[a].push([b,i]);g[b].push([a,i])});
 let cnt=0, use=Array(eds.length).fill(0), path=[];
 const dfs=(v,S,k)=>{if(k===n){if(mode==='cycle'){for(const [w,i] of g[v])if(w===s&&path[0]<i){cnt++;use[i]++;for(const j of path)use[j]++}}else if(v===t){cnt++;for(const j of path)use[j]++}return} 
 for(const [w,i] of g[v])if(!(S&(1<<w))&&(mode==='cycle'||w!==t||k===n-1)){path.push(i);dfs(w,S|(1<<w),k+1);path.pop()}};
 dfs(s,1<<s,1);return{cnt,use};
}
function pstates(n,eds,s,t){
 const g=Array(n).fill(0);for(const [a,b] of eds){g[a]|=1<<b;g[b]|=1<<a}let full=(1<<n)-1,dp=new Map();
 function f(v,S){if(v===t)return +(S===full);let h=S*n+v;if(dp.has(h))return dp.get(h);let k=0,a=g[v]&~S;while(a){let b=a&-a;a^=b;k+=f(31-Math.clz32(b),S|b)}dp.set(h,k);return k}
 return f(s,1<<s)
}

let fixtures=0,pairs=0,edgeChecks=0,degreeChecks=0,crossChecks=0,paths=0,classes={};
for(let n=7;n<=16;n++)for(let trial=0;trial<60;trial++){
 const R=Array.from({length:n},(_,i)=>[i,(i+1)%n]), seen=new Set(R.map(e=>ek(...e))), E=R.slice(),d=Array(n).fill(2);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(!seen.has(ek(a,b))&&d[a]<4&&d[b]<4&&rng(100)<25){E.push([a,b]);d[a]++;d[b]++}
 const U=Array.from({length:n},(_,i)=>i).filter(i=>d[i]%2===0), C=walk(n,E,0,0,'cycle'), pathUse=E.map(()=>0),portUse=d.map(()=>0);let P=0;
 for(let i=0;i<U.length;i++)for(let j=i+1;j<U.length;j++){
  const a=U[i],b=U[j],p=walk(n,E,a,b,'path');if(fixtures%13===0){assert.equal(p.cnt,pstates(n,E,a,b));crossChecks++}
  pairs++;P+=p.cnt;portUse[a]+=p.cnt;portUse[b]+=p.cnt;for(let k=0;k<E.length;k++)pathUse[k]+=p.use[k];
 }
 assert(portUse.every(x=>x%2===0));degreeChecks+=U.length;
 assert(pathUse.every((x,i)=>(x+(n%2===0?C.use[i]:0))%2===0));edgeChecks+=E.length;
 if(n%2===0)assert(P%2===0);
 if(n%2&&U.length){const A=walk(n+1,E.concat(U.map(v=>[v,n])),0,0,'cycle');assert.equal(A.cnt,P);assert(A.use.every(x=>x%2===0))}
 classes[U.length]=(classes[U.length]||0)+1;fixtures++;paths+=P;
}
console.log(JSON.stringify({fixtures,pairs,edgeChecks,degreeChecks,crossChecks,paths,classes}));