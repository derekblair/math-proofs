'use strict';
const assert=require('node:assert/strict');
const W=[240,240,960,960,771,771,15,15,60,60];
const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
const ix=x=>31-Math.clz32(x&-x);
function each(m,f){for(let b=m;b;b&=b-1)f(ix(b));}
const slots=[...Array(10).keys()],full=1023;
const P=[4,1,6,3,8,5,0,7,2,9];
function realize(x){
 return slots.map(i=>slots.reduce((m,j)=>m|((W[x[i]]>>x[j]&1)<<j),0));
}
const planted=realize(P), lowGroup=slots.filter(i=>P[i]%2===0);
assert(lowGroup.every(i=>lowGroup.filter(j=>planted[i]>>j&1).length===2));
const A=Array(10).fill(0),N=A.slice();
function set(i,j,a){const V=a?A:N;V[i]|=1<<j;V[j]|=1<<i;}
for(const i of lowGroup)for(const j of lowGroup)if(i<j)set(i,j,planted[i]>>j&1);
for(const [i,j] of [[0,3],[2,7],[4,1],[6,5],[8,9],[1,3]])set(i,j,planted[i]>>j&1);
const AUT=[];
const Q=[];
function au(u){
 const i=Q.length;
 if(i===10){AUT.push(Q.slice());return;}
 each(full^u,j=>{
  if(Q.every((k,h)=>(W[i]>>h&1)===(W[j]>>k&1))){Q.push(j);au(u|1<<j);Q.pop();}
 });
}
au(0);assert.equal(AUT.length,320);
function fit(A,N,canon){
 const order=canon?slots.slice().sort((i,j)=>pop(A[j]|N[j])-pop(A[i]|N[i])):slots.slice().reverse();
 const x=Array(10).fill(-1), Z=Array(10).fill(-1),S=new Set();let leaf=0;
 function go(t,u){
  if(t===10){S.add(realize(Z).join(','));leaf++;return;}
  const v=order[t];
  each(full^u,j=>{
   if(!x.slice(0,t).every((k,h)=>!(A[v]>>order[h]&1)||W[j]>>k&1)||!x.slice(0,t).every((k,h)=>!(N[v]>>order[h]&1)||!(W[j]>>k&1)))return;
   x[t]=j;Z[v]=j;
   if(!canon||!AUT.some(p=>{for(let h=0;h<=t;h++)if(p[x[h]]!==x[h])return p[x[h]]<x[h];return false;}))go(t+1,u|1<<j);
  });
 }
 go(0,0);
 return [leaf,[...S].sort()];
}
const [n,Awords]=fit(A,N,true),[m,Bwords]=fit(A,N,false);
assert.equal(n,Awords.length);assert.deepEqual(Awords,Bwords);
assert(Awords.includes(planted.join(',')));assert.equal(m,n*AUT.length);
const X=Array(10).fill(0),Y=X.slice();X[0]=6;X[1]=5;X[2]=3;
assert.deepEqual(fit(X,Y,true),[0,[]]);assert.deepEqual(fit(X,Y,false),[0,[]]);
console.log('PASS saturated h10 projection exact positive/negative',n,m,AUT.length);
