'use strict';
const check=(n)=>{
const p=(i,j)=>(1<<i)|(1<<j), E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push(p(i,j));
const G=[[p(0,1),p(0,2),p(0,3)],[p(1,2),p(1,3),p(2,3)]];
for(let i=4;i+2<n;i+=3)G.push([p(i,i+1),p(i,i+2),p(i+1,i+2)]);
const N=G.length;let checks=0;const ds=[];
function run(i,U,chosen){checks++;const count=G.reduce((a,g,k)=>a+((chosen>>k&1)||g.every(e=>e&U)?1:0),0);if(count>ds.length)throw Error("unfair "+JSON.stringify({ds,count}));if(ds.length===N-1)return;for(let j=i;j<E.length;j++){ds.push(E[j]);const t=G.findIndex(g=>g.includes(E[j]));run(j+1,U|E[j],chosen|(t<0?0:1<<t));ds.pop();}}run(0,0,0);
return {n,N,checks};
};
const q=Array.from({length:10},(_,i)=>check(i+4));
if(q.some(x=>x.N!==Math.ceil(x.n/3)))throw Error('incorrect construction size');
console.log(JSON.stringify(q));
