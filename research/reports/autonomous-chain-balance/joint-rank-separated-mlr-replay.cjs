"use strict";
let seed=0x713bf9;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function words(p,r,d,L){let n=p.length,W=[],a=[];function f(mask){let k=L+a.length;if(k===L+n){W.push(a.slice());return}for(let j=0;j<n;j++)if(!(mask>>j&1)&&!(p[j]&~mask)&&r[j]<=k&&k<=d[j]){a.push(j);f(mask|1<<j);a.pop()}}f(0);return W}
let fixtures=0,comparisons=0,strict=0,nontrivial=0,paths=0,mixedSteps=0,zeroRHS=0,mixedOrders=0,mixedFail=0;
for(let tr=0;tr<10000;tr++){let n=3+rnd(6),p=Array(n).fill(0),r=[],d=[],den=rnd(65);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<den)p[j]|=1<<i;for(let j=0;j<n;j++){r[j]=rnd(3)?-20:1+rnd(n-1);d[j]=rnd(3)?20:1+rnd(n-1)}
let S=[],k=2+rnd(Math.min(4,n-1)-1);while(S.length<k){let y=rnd(n);if(!S.includes(y))S.push(y)}let A=new Map,B=new Map;let left=1-(2+rnd(Math.min(3,n-1)));for(let [M,L] of [[A,1],[B,left]])for(let w of words(p,r,d,L)){let v=S.map(y=>w.indexOf(y)+L).join(",");M.set(v,(M.get(v)??0)+1)}if(!A.size||!B.size)continue;fixtures++;
let V=[...new Set([...A.keys(),...B.keys()])].map(key=>({key,v:key.split(",").map(Number)}));const order=v=>[...Array(k).keys()].sort((i,j)=>v[i]-v[j]).join(",");
for(let a of V)for(let b of V)if(a.v.every((v,i)=>v<=b.v[i])){let same=order(a.v)===order(b.v),L=(A.get(b.key)??0)*(B.get(a.key)??0),R=(A.get(a.key)??0)*(B.get(b.key)??0);
if(!same){mixedOrders++;if(L<R)mixedFail++;}comparisons++;if(L<R)throw Error(JSON.stringify({p,r,d,S,a,b,L,R}));if(L>R)strict++;if(!R){zeroRHS++;continue}nontrivial++;if(!A.get(b.key)||!B.get(a.key))throw Error("endpoint exchange");let ord=[...Array(k).keys()].sort((i,j)=>b.v[j]-b.v[i]),c=a.v.slice();for(let i of ord){c[i]=b.v[i];let key=c.join(",");if(!A.get(key)||!B.get(key))throw Error(JSON.stringify({p,r,d,S,a,b,c,why:"mixed infeasible"}));mixedSteps++}paths++;
}}
console.log({fixtures,comparisons,strict,nontrivial,paths,mixedSteps,zeroRHS,mixedOrders,mixedFail});