"use strict";
const run=()=>{
function field(p,e,poly){
 const q=p**e, digs=Array.from({length:q},(_,a)=>Array.from({length:e},()=>{let z=a%p;a=Math.floor(a/p);return z;}));
 const add=(a,b)=>digs[a].reduceRight((v,z,i)=>v*p+(z+digs[b][i])%p,0);
 const mul=(a,b)=>{let c=Array(2*e-1).fill(0);for(let i=0;i<e;i++)for(let j=0;j<e;j++)c[i+j]=(c[i+j]+digs[a][i]*digs[b][j])%p;for(let k=2*e-2;k>=e;k--)for(let i=0;i<e;i++)c[k-e+i]=(c[k-e+i]+p*p-poly[i]*c[k])%p;return c.slice(0,e).reduceRight((v,z)=>v*p+z,0);};
 return {q,A:Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>add(a,b))),M:Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>mul(a,b)))};
}
let results=[];
for(let [s,p,e,poly] of [[2,2,2,[1,1]],[3,3,2,[1,0]],[4,2,4,[1,1,0,0]],[5,5,2,[2,0]]]){
 const {q,A,M}=field(p,e,poly),V=[]; if(q!==s*s)throw Error("field size");
 for(let x=1;x<q;x++)if(!M[x].includes(1))throw Error("not a field");
 for(let a=0;a<q;a++)for(let b=0;b<q;b++)V.push([1,a,b]); for(let a=0;a<q;a++)V.push([0,1,a]);V.push([0,0,1]);
 let N=V.length,all=V.map((_,i)=>i),pow=Array.from({length:q},(_,a)=>{let y=1;for(let k=0;k<=s;k++)y=M[y][a];return y;});
 const inc=V.map(l=>V.map(v=>A[A[M[l[0]][v[0]]][M[l[1]][v[1]]]][M[l[2]][v[2]]]===0));
 const U=all.filter(i=>{let [a,b,c]=V[i].map(x=>pow[x]);return A[A[a][b]][c]===0;});
 if(U.length!==s**3+1)throw Error("unital size");
 const us=new Set(U),type=all.map(l=>U.filter(a=>inc[l][a]).length);
 if(type.some(x=>x!==1&&x!==s+1))throw Error("unital line multiplicity");
 let trials=0;
 for(let P of all.filter(x=>!us.has(x)).slice(0,9)){
  let Cs=all.filter(l=>inc[l][P]&&type[l]===s+1);if(Cs.length!==q-s)throw Error("secants through P");
  for(let off=0;off<Math.min(Cs.length,7);off++){
   let S=Array.from({length:s-1},(_,i)=>Cs[(off+i)%Cs.length]);
   const B=U.filter(x=>S.some(l=>inc[l][x])),T=all.filter(l=>type[l]===1&&B.some(x=>inc[l][x]));
   let ss=new Set([...S,...T]),chosen=U.filter(x=>!B.includes(x)),outside=all.filter(x=>!us.has(x));
   let leftovers=all.filter(l=>!chosen.some(x=>inc[l][x]));if(leftovers.length!==ss.size||leftovers.some(l=>!ss.has(l)))throw Error("residual");
   for(let l of S){let x=outside.find(x=>x!==P&&inc[l][x]&&!T.some(j=>inc[j][x]));if(x===undefined)throw Error("secant point");chosen.push(x);}
   for(let l of T){let x=outside.find(x=>inc[l][x]&&!T.some(j=>j!==l&&inc[j][x]));if(x===undefined)throw Error("tangent point");chosen.push(x);}
   let marked=Array(N).fill(false);for(let x of chosen){let hit=false;for(let l=0;l<N;l++)if(inc[l][x]&&!marked[l]){marked[l]=true;hit=true;}if(!hit)throw Error("illegal prefix");}
   if(marked.includes(false)||chosen.length!==s**3+s)throw Error("not optimum-sized witness");trials++;
  }
 }
 results.push({s,q,v:N,unital:U.length,oneSide:s**3+s,trials});
}
return results;
};
const pg4=()=>{
function gf4(a,b){let z=0;for(;b;b>>=1){if(b&1)z^=a;a<<=1;if(a&4)a^=7;}return z;}
let V=[];for(let a=0;a<4;a++)for(let b=0;b<4;b++)V.push([1,a,b]);for(let a=0;a<4;a++)V.push([0,1,a]);V.push([0,0,1]);
let n=V.length,row=V.map(v=>V.reduce((s,w,i)=>+!(gf4(v[0],w[0])^gf4(v[1],w[1])^gf4(v[2],w[2]))*(1<<i)+s,0));
let N=(1<<n)-1, dp=new Int8Array(N+1),prev=new Int8Array(N+1);dp.fill(-1);prev.fill(-1);dp[N]=0;let visited=1;
function longest(m){if(dp[m]>=0)return dp[m];let best=-1,p=-1;for(let i=0;i<n;i++){let next=m|row[i];if(next===m)continue;let t=1+longest(next);if(t>best){best=t;p=i;}}dp[m]=best;prev[m]=p;visited++;return best;}
let len=longest(0),m=0,trace=[];while(m!==N){let t=prev[m],next=m|row[t];trace.push([t,next^m]);m=next;}
return {len,total:2*len,visited,trace,row,V};
};
const direct=pg4();
if(direct.total!==20||direct.visited!==25237)throw Error("PG(2,4) replay mismatch");
console.log(JSON.stringify({unital:run(),pg4:{oneSide:direct.len,total:direct.total,states:direct.visited,trace:direct.trace}}));
