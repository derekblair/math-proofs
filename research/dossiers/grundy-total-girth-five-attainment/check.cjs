"use strict";
const run=()=>{
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
function opt(m){let cache=new Map();function go(c){if(cache.has(c))return cache.get(c);let z=0;for(let s of m)if((c|s)!==c)z=Math.max(z,1+go(c|s));cache.set(c,z);return z;}return [go(0),cache.size];}
let variants=0,states=0,sharp=0,girth5=0,triangle=0;
for(let t=3;t<=5;t++){
 let es=[];for(let u=0;u<t;u++)for(let v=u+1;v<t;v++)es.push([u,v]);
 for(let m=0;m<1<<es.length;m++){
  let E=es.filter((_,j)=>m&(1<<j)),base=Array(t).fill(0);
  for(let [x,y] of E){base[x]|=1<<y;base[y]|=1<<x;}if(base.some(z=>pop(z)<2))continue;
  let A=Array(t+E.length).fill(0);
  for(let k=0;k<E.length;k++)for(let v of E[k]){A[v]|=1<<(t+k);A[t+k]|=1<<v;}
  for(let u=0;u<t;u++)for(let v=u+1;v<t;v++){
   A[u]|=1<<v;A[v]|=1<<u;
   for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)if(pop(A[i]&A[j])>1)throw Error("C4");
   let [z,x]=opt(A);states+=x;variants++;if(z>2*t-2)throw Error("upper");
   if(pop(base[u]|1<<v)===t-1||pop(base[v]|1<<u)===t-1){
    if(z!==2*t-2)throw Error("sharp");
    sharp++;
    if(base[u]&(1<<v))triangle++;else if(base[u]&base[v])girth5++;else throw Error("missing odd cycle");
   }
   A[u]^=1<<v;A[v]^=1<<u;
  }
 }
}
let padded=0;for(let N=11;N<=300;N++){let t=4;while(t*(t+1)/2-1<N)t++;let e=N-t;if(e<2*t-4||e>t*(t-1)/2-1)throw Error("order");padded++;}
return {variants,states,sharp,triangle,girth5,padded};
};
console.log(JSON.stringify(run()));
