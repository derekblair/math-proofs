"use strict";
const run=()=>{
function cover(masks){
 let cache=new Map();function go(x){if(cache.has(x))return cache.get(x);let z=0;for(let m of masks){let y=x|m;if(x!==y)z=Math.max(z,1+go(y));}cache.set(x,z);return z;}let value=go(0);return [value,cache.size];
}
let cases=0,states=0,min2=0,orders=new Set();
for(let n=2;n<=5;n++){
 let potential=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)potential.push([i,j]);
 for(let k=1;k<1<<potential.length;k++){
 let e=potential.filter((_,i)=>k&(1<<i)),nb=Array(n).fill(0),adj=Array(n).fill(0);
 for(let i=0;i<e.length;i++){let [u,v]=e[i];nb[u]|=1<<i;nb[v]|=1<<i;adj[u]|=1<<v;adj[v]|=1<<u;}if(nb.some(x=>!x))continue;
 let x=0,c=0;for(let i=0;i<n;i++)if(!(x&(1<<i))){c++;x|=1<<i;let todo=[i];while(todo.length){let j=todo.pop(),next=adj[j]&~x;x|=next;for(let t=0;t<n;t++)if(next&(1<<t))todo.push(t);}}
 let [a,sa]=cover(nb),[b,sb]=cover(e.map(([u,v])=>(1<<u)|(1<<v)));if(a!==n-c||b!==n-c)throw Error("subdivision count");
 if(adj.every(x=>x&(x-1))){let N=n+e.length;min2++;orders.add(N);if((a+b)**2<2*N)throw Error("universal lower");}
 cases++;states+=sa+sb;
 }
}
for(let N=8;N<=250;N++){let t=3;while(t*(t+1)/2<N)t++;if(2*t>N||N-t>t*(t-1)/2)throw Error("padding range");}
let td=0, tdPairs=0;
for(let q of [3,5,7,11])for(let d=2;d<=q;d++){
 const deg=Array(d*q).fill(0),seen=new Set();
 for(let a=0;a<q;a++)for(let b=0;b<q;b++){
  let block=Array.from({length:d},(_,i)=>i*q+(a*i+b)%q);
  for(let v of block)deg[v]++;
  for(let i=0;i<d;i++)for(let j=i+1;j<d;j++){
   let p=block[i]*(d*q)+block[j];if(seen.has(p))throw Error("repeated design pair");seen.add(p);tdPairs++;
  }
 }
 if(deg.some(x=>x!==q))throw Error("bad design degree");td++;
}
return {cases,states,min2,orders:orders.size,orderChecks:243,td,tdPairs};
};
console.log(JSON.stringify(run()));
