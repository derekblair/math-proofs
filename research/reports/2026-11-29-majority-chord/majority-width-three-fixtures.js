"use strict";

function census(P) {
  const n=P.length, I=(1<<n)-1, e=Array.from({length:n},()=>Array(n).fill(0n));
  let total=0n;
  const word=[];
  function visit(mask) {
    if(mask===I) {
      total++;
      for(let i=0;i<word.length;i++)for(let j=i+1;j<word.length;j++)e[word[i]][word[j]]++;
      return;
    }
    for(let x=0;x<n;x++) {
      if((mask&(1<<x)) || (P[x]&mask)!==P[x])continue;
      word.push(x);
      visit(mask|(1<<x));
      word.pop();
    }
  }
  visit(0);
  return {total,e};
}
function verify(P,order,chains,triple,expectedTotal,expectedAdjacent,expectedBest,pair) {
  const n=P.length;
  if(chains.length!==3 || triple.length!==3 || new Set(triple).size!==3)throw Error("width evidence");
  const covered=chains.flat().sort((a,b)=>a-b);
  if(covered.length!==n || covered.some((u,i)=>u!==i))throw Error("chain cover");
  for(const chain of chains)for(let i=1;i<chain.length;i++){
    if(!(P[chain[i]]&(1<<chain[i-1])))throw Error("chain comparability");
  }
  for(const x of triple)for(const y of triple)if(P[x]&(1<<y))throw Error("not antichain");
  for(let i=0;i<n;i++) {
    if(P[i]&(1<<i))throw Error("reflexive");
    for(let j=0;j<n;j++)if((P[i]&(1<<j)) && (P[j]&~P[i]))throw Error("not closed");
  }
  const {total,e}=census(P);
  if(total!==expectedTotal)throw Error("extension count");
  const adj=[], maximizers=[];
  let best=0n;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++) {
    const numerator=e[order[j]][order[i]];
    if(numerator*2n>=total)throw Error("not a strict majority order");
    if(j===i+1)adj.push(numerator);
    if(numerator>best){
      best=numerator;
      maximizers.length=0;
    }
    if(numerator===best)maximizers.push([order[i],order[j]]);
  }
  if(adj.reduce((a,b)=>a>b?a:b,0n)!==expectedAdjacent || best!==expectedBest)throw Error("max count");
  if(maximizers.length!==1 || maximizers[0].join()!==pair.join())throw Error("unique maximizer");
  return {total:total.toString(),adj:adj.map(x=>x.toString()),best:best.toString(),maximizers};
}

console.log(verify([16,0,17,23,0,16,2,95,223,114],[4,1,0,5,2,6,3,7,9,8],[[4,0,2,3,7,8],[1,6,9],[5]],[5,2,6],347n,171n,172n,[5,6]));
console.log(verify([0,0,2,1,1,23,17,1855,55,311,9],[0,1,4,2,3,5,8,10,6,9,7],[[0,4,6],[1,2,5,8,9,7],[3,10]],[8,10,6],1017n,498n,506n,[8,6]));
console.log(verify([0,8,10,0,8,24,56,120,248,510,1022,2046,505,1],[3,4,1,5,0,6,7,2,8,13,9,12,10,11],[[3,4,5,6,7,8,12],[1,2,9,10,11],[0,13]],[1,5,0],7750n,3844n,3865n,[1,0]));
