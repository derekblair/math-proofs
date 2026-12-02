"use strict";
const assert=require("node:assert/strict");
const E=Array.from({length:5},(_,i)=>Array.from({length:4-i},(_,j)=>[i,i+1+j])).flat();
const ALL=(1<<E.length)-1;
const pop=x=>x.toString(2).split("1").length-1;
const support=Array.from({length:ALL+1},(_,M)=>E.reduce((mask,[i,j],k)=>mask|(((M>>k)&1)?(1<<i)|(1<<j):0),0));
const frontier=M=>pop(support[M]&support[ALL^M]);
const yieldLabels=(n,f)=>{for(let x=0;x<n**5;x++){let t=x;const a=[];for(let j=0;j<5;j++){a.push(t%n);t=Math.floor(t/n);}f(a);}};
let cuts=0, balanced=0, checkedBlocks=0;
for(const n of [2,3])for(let M=0;M<=ALL;M++){
 const allRows=new Map(),allCols=new Map(),K=ALL^M;
 function label(a,S){return E.flatMap(([i,j],k)=>((S>>k)&1)?[a[i],a[j]]:[]).join("");}
 yieldLabels(n,a=>{
  const r=label(a,M), s=label(a,K);
  if(!allRows.has(r))allRows.set(r,new Set());
  if(!allCols.has(s))allCols.set(s,new Set());
  allRows.get(r).add(s);allCols.get(s).add(r);
 });
 // Coefficient rows are all-ones blocks: any two row supports are equal or disjoint,
 // so counting their distinct supports is literal rank over every field.
 const observed=new Set(),unique=new Set([...allRows.values()].map(xs=>[...xs].sort().join(",")));
 for(const list of unique){
  const cs=list.split(",");
  for(const col of cs){assert(!observed.has(col));observed.add(col);}
 }
 assert.equal(observed.size,allCols.size);
 assert.equal(unique.size,n**frontier(M));
 const s=pop(M);if(s>=4&&s<=6){assert(frontier(M)>=4);balanced++;}
 cuts++;checkedBlocks+=unique.size;
}
const star=E.reduce((z,e,i)=>z|((e[0]===0)?1<<i:0),0);
for(let M=1;M<=ALL;M++)if((M&star)===M||(M&(ALL^star))===M)assert(frontier(M)<=4);
const best=Array(ALL+1).fill(Infinity);
for(let S=1;S<=ALL;S++){
 if(pop(S)===1){best[S]=frontier(S);continue;}
 const first=S&(-S);
 for(let A=(S-1)&S;A;A=(A-1)&S)if(A&first)
   best[S]=Math.min(best[S],Math.max(frontier(S),best[A],best[S^A]));
}
assert.equal(best[ALL],4);
let positiveIdentities=0;
for(const M of [0,star,21,53,683,ALL]){
 const sh=support[M]&support[ALL^M];
 for(const [x,y] of [[0,0],[0,1],[31,31],[13,26]]){
  // Each of ten delta tables is evaluated as (1+delta)-1. The 2^10
  // positive-input clique counts combine to recover the desired delta test.
  let alt=0;
  for(let B=0;B<=ALL;B++){
   let scalar=0;
   yieldLabels(2,a=>{
    scalar+=E.reduce((prod,[i,j],k)=>{
      const val=(M>>k)&1?x:y;
      const hit=a[i]===((val>>i)&1)&&a[j]===((val>>j)&1);
      return prod*(1+(((B>>k)&1)&&hit?1:0));
    },1);
   });
   alt+=((10-pop(B))&1?-1:1)*scalar;
  }
  assert.equal(alt,((x^y)&sh)?0:1);positiveIdentities++;
 }
}
console.log(JSON.stringify({cuts,balanced,checkedBlocks,binaryTreeBondExponent:best[ALL],positiveIdentities}));
