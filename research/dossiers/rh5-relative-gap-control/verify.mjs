import assert from 'node:assert/strict';
const scales=[[1,2],[1,1],[2,1]], shifts=[0,200], m=4, W=40, L=13000, sourceDuration=900;
function oracle(cells,information,target) {
 const tables=new Map();
 for(const c of cells){
  const z=JSON.stringify(information(c)), t=JSON.stringify(target(c));
  if(!tables.has(z))tables.set(z,new Map());
  const v=tables.get(z);v.set(t,(v.get(t)??0)+1);
 }
 return [...tables.values()].reduce((s,t)=>s+Math.max(...t.values()),0);
}
function disjoint(values){const a=[...new Set(values)].sort((a,b)=>a-b);return a.slice(1).every((t,i)=>t-a[i]>2*W);}
let count=0, lead=L, tail=L, clear=L, unaligned=0;
for(const [p,q] of scales) {
 const a=shifts.map((shift,id)=>{
  const c=[];
  for(let i=0;i<m;i++)for(let j=0;j<m;j++)for(let swap=0;swap<2;swap++){
   const x0=p*(900+i*400)/q, y0=p*(3500+shift+j*400)/q;
   const dist=t=>Math.min(t%100,100-t%100), phase=q===2?50:0;
   if(dist(x0)>W||dist(y0)>W)unaligned++;
   const x=x0+phase, y=y0+phase, du=p*sourceDuration/q;
   assert(x%100===0&&y%100===0&&dist(y-x)===0);
   assert(Number.isInteger(x)&&Number.isInteger(y)&&x>W&&y+du+W<L);
   assert(y-x-du>W); lead=Math.min(lead,x);tail=Math.min(tail,L-y-du);clear=Math.min(clear,y-x-du);
   c.push({x,y,d:y-x,swap,A:swap?y:x,B:swap?x:y});
  }
  assert(disjoint(c.map(a=>a.x))&&disjoint(c.map(a=>a.y))&&disjoint(c.map(a=>a.d))&&disjoint(c.map(a=>a.A)));
  assert(new Set(c.map(a=>a.A)).size===8);
  const elapsedZ=a=>a.swap, both=a=>[a.A,a.B];
  assert.equal(oracle(c,elapsedZ,a=>a.d),8);
  assert.equal(oracle(c,a=>[a.swap,a.x],a=>a.d),8);
  assert.equal(oracle(c,a=>[a.swap,a.y],a=>a.d),8);
  assert.equal(oracle(c,a=>[a.swap,a.d],both),14);
  assert.equal(oracle(c,elapsedZ,both),2);
  assert.equal(oracle(c,a=>null,a=>a.A),4);
  assert.equal(oracle(c,a=>null, both),1);
  assert.equal(oracle(c,a=>[a.swap,a.x,a.d],both),32);
  assert.equal(oracle(c,a=>[a.swap,a.y,a.d],both),32);
  count+=c.length;
  return new Set(c.map(a=>a.d));
 });
 assert([...a[0]].every(d=>[...a[1]].every(e=>Math.abs(d-e)>2*W)));
}
assert.deepEqual([count,lead,tail,clear],[192,500,1400,250]);
assert.equal(unaligned,64);
let grids=0;
function subsets(n,k,i=0,t=[]){
 if(k===0)return [t];if(i===n)return [];
 return [...subsets(n,k-1,i+1,[...t,i]),...subsets(n,k,i+1,t)];
}
for(let k=2;k<=4;k++)for(const X of subsets(7,k))for(const Y of subsets(7,k)){
 const size=new Set(X.flatMap(x=>Y.map(y=>y-x))).size;
 assert(size>=2*k-1); grids++;
}
console.log({count,lead,tail,clear,grids,gapOnlyJoint:'7/16',oneOnsetGap:'1/4',blindJointGivenOrder:'1/16'});
