import assert from "node:assert/strict";
const range=n=>Array.from({length:n},(_,i)=>i);
function* prod(n,k){if(!k){yield [];return;}for(const t of prod(n,k-1))for(let a=0;a<n;a++)yield [a,...t];}
function comb(a,k){return k?a.flatMap((x,i)=>comb(a.slice(i+1),k-1).map(t=>[x,...t])):[[]];}
function id(x,n){return x.reduce((p,v)=>p*n+v,0);}
let states=0, candidates=0, seed=91631;
const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>31;};
for(const [h,s,n] of [[2,1,2],[2,1,3],[3,1,2],[3,2,2],[3,1,3],[3,2,3],[4,3,2],[5,4,2]]){
 const free=range(h).map(v=>v+s), key=range(s), js=comb(free,h-s), all=comb(range(h+s),h);
 for(const u of prod(n,s))for(const y of prod(n,h)){
  const selected=[...u,...y];
  const makeD=n**h<=8?range(2**(n**h)).map(mask=>range(n**h).map(i=>(mask>>>i)&1))
    :Array.from({length:3},()=>range(n**h).map(rand));
  for(const data of makeD){
   let answer=0;
   for(const v of prod(n,h+s)){
    const ok=all.every(scope=>{
     if (scope.every(i=>i>=s)) return data[id(v.slice(s),n)]===1;
     const containsKey=key.every(i=>scope.includes(i));
     if(containsKey && js.some(J=>J.every(j=>scope.includes(j)))) return scope.every(i=>v[i]===selected[i]);
     return true;
    });
    if (ok) answer++;
    candidates++;
   }
   assert.equal(answer,data[id(y,n)]);
   states++;
  }
 }
}
console.log({states,candidates});
