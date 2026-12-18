"use strict";
function assert(b,m){if(!b)throw Error(m);}
const A=31n,D=160n,H=D-A,target=[201601n,102400n];
const charges={
 scan:[D+H,D],allLow:[D+4n*A,D],pairSetup:[D+2n*A,D],light:[D+5n*A,D],
 bothHigh:[(2n*D+H)**2n,4n*D*D],heavy:[(2n*D+H)**2n,4n*D*D],
 matchedK24:[1956n,1000n],actualApexRim:[1902n,1000n],matchedK4:[425n,216n],
 theta224:[13n,7n],shortTransfer:[5n,3n],bareWheel:[19n,10n],K24:[7n,4n]};
assert(D+2n*A-3n*A===H,"heavy count");
assert(2n*D>H,"curved W regime");
for(const [k,[p,q]] of Object.entries(charges)){
 const delta=target[0]*q-target[1]*p;
 assert(delta>0n||((k==='bothHigh'||k==='heavy')&&delta===0n),k);
}
console.log(JSON.stringify({target:target.map(String),charge:Object.fromEntries(Object.entries(charges).map(([k,v])=>[k,v.map(String)]))}));
