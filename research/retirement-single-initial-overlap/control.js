"use strict";
const assert=require("node:assert/strict");
let seed=692427;
const rnd=()=>(seed=(Math.imul(1664525,seed)+1013904223)>>>0);
const capsOfPairs=[[3,17,18],[12,20,24]];
const labels=[19,28,...capsOfPairs.flat(),1,2,4,8,16];
const M=labels.length;
function build(mask) {
  const es=labels.map(()=>[]);
  for(let i=0;i<M;++i)for(let j=i+1;j<M;++j){
    if((labels[i]&labels[j])!==labels[j])continue;
    if(j>=8&&(i<2 || mask.popf(i,j))) es[i].push(j);
    else if(j<8&&mask.pair(i,j))es[i].push(j);
  }
  return es;
}
const fixtures=[
 [build({pair:()=>true,popf:()=>true}),true,true,true],
 [build({pair:(i,j)=>i===0||j===5,popf:()=>true}),true,false,true],
 [build({pair:()=>false,popf:()=>true}),false,false,false],
];
function recs(es) {
  const cp=Array(M).fill(0), de=cp.slice();
  for(let i=M-1;i>=0;--i){
    cp[i]=i>=8?labels[i]:0; de[i]=1<<i;
    for(const v of es[i]) {cp[i]|=cp[v]; de[i]|=de[v];}
  }
  const uniq=[...new Set(cp)];
  assert(uniq.length>0);
  let firings=0;
  const localmemo=new Map();
  function L(v) {
    if(localmemo.has(v))return localmemo.get(v);
    let win=true;
    for(let b=cp[v];b;b&=b-1){
      const wanted=cp[v]^(b&-b);
      if(!wanted)continue;
      let lane=false;
      for(let j=0;j<M;++j)if((de[v]>>j&1)&&cp[j]===wanted){
        ++firings;
        if(L(j)) {lane=true;break;}
      }
      if(!lane){win=false;break;}
    }
    localmemo.set(v,win);
    return win;
  }
  const pairsByCap=Array.from({length:32},()=>[]);
  for(let i=0;i<M;++i){
    pairsByCap[cp[i]].push(1<<i);
    for(let j=i+1;j<M;++j) pairsByCap[cp[i]|cp[j]].push(1<<i|1<<j);
  }
  const memo=new Map();
  function G(vertices,live) {
    if(memo.has(vertices))return memo.get(vertices);
    let future=0;
    for(let t=vertices;t;t&=t-1)future|=de[31-Math.clz32(t&-t)];
    let win=true;
    for(let x=live;x;x&=x-1) {
      const T=live^(x&-x);
      if(!T)continue;
      let found=false;
      for(const S of pairsByCap[T]) if((future&S)===S){
        ++firings;
        if(G(S,T)) {found=true;break;}
      }
      if(!found){win=false;break;}
    }
    memo.set(vertices,win);
    return win;
  }
  const a=L(0),b=L(1),g=G(3,31);
  // In this fixture each private pair can always follow the pure private
  // lifetime iff the untouched initial root has that pair descendant.
  const pv=[0,1].map(i=>cp.some((x,j)=>(de[i]>>j&1)&&x===(i===0?3:12)));
  return [a,b,g,memo.size,localmemo.size,firings,pv];
}
for(const [es,a,b,g] of fixtures)assert.deepEqual(recs(es).slice(0,3),[a,b,g]);
let global=0,one=0,bothLose=0,gs=0,ls=0,tr=0;
for(let model=0;model<8192;++model){
  // Independently vary accessible pairs, which literal leaves the pair
  // reaches, and the successor arcs; all roots retain their declared cap.
  const es=build({pair:()=>((rnd()>>>22)&3)!==2,popf:()=>((rnd()>>>22)&3)!==3});
  const [a,b,g,m,l,t,pv]=recs(es);
  if(g) {assert(a||b);++global;if(a!==b)++one;assert(pv.every(Boolean));}
  if(!a&&!b)++bothLose;
  if(a&&pv[1]||b&&pv[0]) assert(g);
  gs+=m;ls+=l;tr+=t;
}
assert(global>0&&bothLose>0&&one>0);
console.log("literal two-lane games 8192;",global,"global wins,",one,"with only one local winner;",bothLose,"both-local-lose;");
console.log("state checks",gs,"global",ls,"local",tr,"legal candidate successors;");
const val=m=>m<2?0:(m-2)*(2**(m-1)-1);
let partitions=0;
for(let n=1;n<=22;++n) for(let s=1;s<=n;++s) {
  let low=Infinity;
  function rec(rest,parts,maxP,w){
    if(!parts){if(rest===0){++partitions;low=Math.min(low,w);}return;}
    for(let a=1;a<=Math.min(maxP,rest-parts+1);++a)
      if(rest-a<=(parts-1)*a)rec(rest-a,parts-1,a,w+val(a));
  }
  rec(n,s,n,0);
  const b=Math.floor(n/s),r=n%s;
  assert.equal(low,(s-r)*val(b)+r*val(b+1));
}
console.log("balanced-cost test",partitions,"integer partitions");
