import assert from "node:assert/strict";
const seq=n=>Array.from({length:n},(_,i)=>i);
const comb=(a,k)=>k?a.flatMap((x,i)=>comb(a.slice(i+1),k-1).map(v=>[x,...v])):[[]];
function* tuples(n,k){if(!k){yield [];return;}for(const v of tuples(n,k-1))for(let i=0;i<n;i++)yield [i,...v];}
let rng=7169200;
const rand=m=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return (rng>>>7)%m;};
const id=(n,v)=>v.reduce((p,z)=>p*n+z,0);
let liveTests=0,rejections=0,fixtures=0,exactEvents=0;
for(const [h,k,n] of [[2,3,3],[3,4,3],[3,5,3],[4,6,2],[4,7,2],[5,9,2]]){
 const C=comb(seq(k),h), choices=seq(k).map(c=>C.map((S,i)=>S.includes(c)?i:-1).filter(v=>v>=0));
 for(let r=0;r<60;r++){
  const kind=seq(k).map(c=>seq(n).map(()=>rand(2)?-1:choices[c][rand(choices[c].length)]));
  const free=C.map(()=>seq(n**h).map(()=>rand(2)));
  const original=C.map((J,s)=>{
   const data=[];
   for(const a of tuples(n,h)){
    const m=id(n,a), live=J.every((c,i)=>kind[c][a[i]]<0);
    data[m]=live?free[s][m]:J.some((c,i)=>kind[c][a[i]]===s)?0:rand(2);
   }
   return data;
  });
  for(const a of tuples(n,k)){
   const live=a.every((x,c)=>kind[c][x]<0);
   const full=C.every((J,s)=>original[s][id(n,J.map(c=>a[c]))]);
   if(!live){assert(!full);rejections++;}
   else {assert.equal(full,C.every((J,s)=>free[s][id(n,J.map(c=>a[c]))]));liveTests++;}
  }
  fixtures++;
 }
 for(let j=0;j<k;j++)for(const scope of choices[j])for(const controlling of [0,1]){
   // Condition on all peer labels live. Each excluded label has an independent
   // blocking-scope choice and, outside the blocked scope, a fair edge coin.
   const options=choices[j].flatMap(B=>[0,1].map(bit=>({B,bit})));
   const denom=2*options.length; // add equally many live cases
   const successes=options.filter(({B,bit})=>B!==scope&&bit===controlling).length;
   assert(8*successes>=denom);
   for(let d=1;d<=8;d++){
    assert(8n**BigInt(d)*BigInt(denom-successes)**BigInt(d)
      <= 7n**BigInt(d)*BigInt(denom)**BigInt(d));
    exactEvents++;
   }
 }
}
console.log({fixtures,liveTests,rejections,exactEvents});
