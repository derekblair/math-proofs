'use strict';
const assert=require('node:assert/strict');
const binomial=(n,k)=>{let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v};
function comp(q,d){if(d===1)return [[q]];const all=[];for(let u=0;u<=q;u++)for(const v of comp(q-u,d-1))all.push([u,...v]);return all;}
function anchorCount(K,m,a){
 const mid=K/2,b=K+1-a;
 const h=[a-1,mid-a-1,0,b-mid-2,K-b];
 let N=0n,P=0n,Q=0n;
 for(const A of comp(m,4))for(const B of comp(m,4)){
   const x=[0,...A],z=[...B,0];
   const factor=h.map((w,i)=>binomial(w+x[i],x[i])*binomial(w+x[i]+z[i],z[i])*(i===2?BigInt(1+x[i]+z[i]):1n));
   const v=factor.reduce((u,v)=>u*v,1n);N+=v;
   if(x[1])P+=v;
   else if(x[2])P+=v/BigInt(x[2]+1)*BigInt(x[2]);
   const xi=x.findIndex(q=>q>0),zj=4-z.slice().reverse().findIndex(q=>q>0);
   if(xi<zj)Q+=v;
   if(xi===zj)Q+=v-v/binomial(x[xi]+z[xi],x[xi]);
 }
 return {N,P,Q};
}
const {N,P,Q}=anchorCount(4000,8,1703);
assert(N===386617347468590131731454095799255142325056367n);
assert(P===259442801113853890691201057662414462416135129n);
assert(Q===257010624768069610475652679437460996162445334n);
assert(3n*P>2n*N&&3n*Q<2n*N&&3n*Q>N);
console.log({N:String(N),P:String(P),Q:String(Q)});
const pred=[0,0,2,6,15,6,63,14,127,127,1023,895,3071,7167],trip=[0,3,5];
assert(pred.every((s,i)=>pred.every((t,j)=>!(s>>j&1)||!(t&~s))));
assert(trip.every(i=>trip.every(j=>!(pred[i]>>j&1))));
let T=0;
const H=[0,0,0],E=[0,0,0];
function rec(L,mask){
 if(L.length===pred.length){
   T++;const r=trip.map(x=>L.indexOf(x)+1);
   r.forEach((v,i)=>H[i]+=v);
   if(r[0]>r[1])E[0]++;
   if(r[1]>r[2])E[1]++;
   if(r[0]>r[2])E[2]++;
   return;
 }
 for(let x=0;x<pred.length;x++)if(!(mask>>x&1)&&!(pred[x]&~mask))rec(L.concat(x),mask|1<<x);
}
rec([],0);
assert(T===748&&H.join(',')==='2224,2990,3684'&&E.join(',')==='240,238,162');
assert(H[2]-H[0]<=2*T&&E.every(v=>3*v<T));
console.log({T,H,E});
const small=anchorCount(300,8,129);
assert(small.N===598031517422864311487369955n&&small.P===399903194172171301763671806n&&small.Q===398641774645936314846290742n);
assert(3n*small.P>2n*small.N&&3n*small.Q<2n*small.N&&3n*small.Q>small.N);
console.log(Object.fromEntries(Object.entries(small).map(([k,v])=>[k,String(v)])));