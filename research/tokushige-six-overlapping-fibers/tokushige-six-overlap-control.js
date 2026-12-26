#!/usr/bin/env node
"use strict";

// Exact finite control: max length avoiding a 3/6 block balanced in base
// plus three other rows is 13. A type is a base-3 3-vector; input
// multiplicities are at most two since three copies already form a block.
const types = Array.from({length:27},(_,i)=>i);
const digits = types.map(x=>[x%3,Math.floor(x/3)%3,Math.floor(x/9)]);
const word = {};
for(const d of [1,2]){
  word[d]=[];
  function visit(w,h) {
    if(w.length===3*d){word[d].push(w);return;}
    for(let u=0;u<3;u++) if(h[u]<d){h[u]++;visit([...w,u],h);h[u]--;}
  }
  visit([],[0,0,0]);
}
// A 3-bit slot per (row,hue); no carry for a length <=6.
const enc=digits.map(v=>[0,1,2].map(c=>v.reduce((s,a,j)=>s+2**(9*j+3*((c+3-a)%3)),0)));
function balanced(b){
  const d=b.length/3, target=d*73*(1+512+512**2), t=b.map(x=>enc[x]);
  for(const w of word[d]){
    let s=0;
    for(let j=0;j<b.length;j++) s+=t[j][w[j]];
    if(s===target)return true;
  }
  return false;
}
function pop(x){let k=0;while(x){x &= x-1;k++;}return k;}
function mask(v){return v.reduce((m,x)=>m|(1<<x),0);}
function insist(h){if(!h) throw Error("certificate mismatch");}
const shift=digits.map(a=>digits.map(x=>x.reduce(
  (s,y,j)=>s+3**j*((y-a[j]+3)%3),0)));
const banned = new Set(), known3 = new Set();
function combinations(v,k,fn){
  const q=[];
  function visit(i) {
    if(q.length===k){fn(q);return;}
    for(;i<=v.length-(k-q.length);i++){q.push(v[i]);visit(i+1);q.pop();}
  }
  visit(0);
}
combinations(types,3,b=>{if(balanced(b)){let m=mask(b);known3.add(m);banned.add(m);}});
let distinctSix=0, lineFreeSix=0, balancedLineFreeSix=0;
combinations(types,6,b=>{
  for(let i=0;i<4;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<6;k++)
    if(known3.has((1<<b[i])|(1<<b[j])|(1<<b[k])))return;
  lineFreeSix++;
  if(balanced(b)){banned.add(mask(b));balancedLineFreeSix++;}
});
distinctSix=27*26*25*24*23*22/720;
insist(known3.size===63 && distinctSix===296010 &&
       lineFreeSix===182034 && balancedLineFreeSix===6858);
function canAdd(sel,x){
 let y=1<<x;
 function visit(i,k,m){
  if(k===0)return banned.has(m);
  for(;i<=sel.length-k;i++)if(visit(i+1,k-1,m|(1<<sel[i])))return true;
  return false;
 }
 return !visit(0,2,y)&&!visit(0,5,y);
}
const canonical=[...Array(11)].map(()=>[]), count=Array(11).fill(0);
function dfs(sel,start,m){
 const k=sel.length;
 count[k]++;
 if(k>=7 && sel.every(a=>mask(sel.map(x=>shift[a][x]))>=m))
   canonical[k].push([...sel]);
 if(k===10)return;
 for(let x=start;x<27;x++)if(canAdd(sel,x)){
  sel.push(x);dfs(sel,x+1,m|(1<<x));sel.pop();
 }
}
dfs([0],1,1);
insist(JSON.stringify(count.slice(1))===JSON.stringify([1,26,318,2376,11835,38928,70476,45648,4194,0]));
insist(JSON.stringify(canonical.slice(7,10).map(a=>a.length))===JSON.stringify([10068,5706,474]));
console.log({bannedTriples:known3.size,distinctSix,lineFreeSix,balancedLineFreeSix,
             anchored:count.slice(1),canonical789:canonical.slice(7,10).map(a=>a.length)});
let saturatedFibers;
const seen = new Map();
function balancedCached(b){
 const k=b.reduce((s,x)=>27*s+x,0);
 if(!seen.has(k))seen.set(k,balanced(b));
 return seen.get(k);
}
function peelRep(v,doubled){
 const b=[];
 function visit(i,n,rep){
  if(n===0)return rep&&balancedCached(b);
  if(i===v.length || n>2*(v.length-i))return false;
  if(n>=2 && ((doubled>>i)&1)){
   b.push(v[i],v[i]);if(visit(i+1,n-2,true))return true;b.pop();b.pop();
  }
  b.push(v[i]);if(visit(i+1,n-1,rep))return true;b.pop();
  return visit(i+1,n,rep);
 }
 return visit(0,6,false);
}
for(const n of [14,13]){
 let tests=0, survives=[];
 for(let k=7;k<=9;k++)for(const v of canonical[k]){
  for(let d=0;d<1<<k;d++)if(pop(d)===n-k){
   tests++;
   if(!peelRep(v,d))survives.push([v,v.map((_,i)=>1+((d>>i)&1))]);
  }
 }
 insist(tests===(n===14?229560:449736)&&survives.length===(n===14?0:6));
 if(n===13)saturatedFibers=survives;
 console.log(JSON.stringify({n,tests,survives}));
}



// Spectral shape needed by the overlapping-slice argument.
for(const [vs,cs] of saturatedFibers){
  const incidence=[0,0,0,0];
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
    const h=[0,0,0], label=(v,r)=>r===0?0:digits[v][r-1];
    vs.forEach((v,k)=>h[(label(v,j)-label(v,i)+3)%3]+=cs[k]);
    h.sort((a,b)=>a-b);
    if(h.join(",")==="3,3,7"){incidence[i]++;incidence[j]++;}
    else insist(h.join(",")==="4,4,5");
  }
  insist(incidence.every(x=>x===1));
}
console.log("six saturated fibers: disjoint A/B marginals; A is a matching");
