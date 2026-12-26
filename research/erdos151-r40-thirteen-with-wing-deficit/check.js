'use strict';
const a=require('node:assert/strict');
const T=[140,129,118,104,95,86],f=[29,19,11,2,0,0];
for(let d=4;d<=9;d++)a.equal(d*d+T[d-4],8*d+95+f[d-4]);
for(let p=4;p<=9;p++)for(let q=4;q<=9;q++)if(p+q<=13)
 a(f[p-4]+f[q-4]>=13+8*(13-p-q));
for(let h=4;h<=65;h++)a(169+8*h>24*Math.floor((655-h)/2)-7600);
function subs(n){return Array.from({length:1<<n},(_,k)=>Array.from({length:n},(_,i)=>i).filter(i=>(k>>i)&1));}
function pairs(V){return V.flatMap((x,i)=>V.slice(i+1).map(y=>[x,y]));}
let disjointProofChecks=0,fullWidthChecks=0,fiveChecks=0,survivorIdentityChecks=0;
const all4=subs(4),all5=subs(5),C4=all4.at(-1),C5=all5.at(-1);
for(const A of all4)for(const C of all4){
 if(A.length<=3&&C.length<=3){
   a(pairs(C4).some(O=>O.some(x=>!A.includes(x))&&O.some(x=>!C.includes(x))));
   disjointProofChecks++;
 }
}
for(let mask=0;mask<64;mask++){
 const Edges=pairs(C4), edge=(x,y)=>Edges.some(([i,j],k)=>((mask>>k)&1)&&((x===i&&y===j)||(y===i&&x===j)));
 if(C4.some(i=>pairs(C4.filter(j=>j!==i)).some(([j,k])=>edge(i,j)&&edge(i,k)&&edge(j,k))))continue;
 for(const A of all4)for(const C of all4)if(A.length===4||C.length===4){
  function safe(pool,O){return O.some(x=>!pool.includes(x))||pool.length===4&&!edge(...pool.filter(x=>!O.includes(x)));}
  a(pairs(C4).some(O=>safe(A,O)&&safe(C,O)));fullWidthChecks++;
 }
}
for(const A of all5)for(const C of all5)if(A.length<=4&&C.length<=4){
   a(pairs(C5).some(O=>O.some(x=>!A.includes(x))&&O.some(x=>!C.includes(x))));
   fiveChecks++;
}
// K = vertices common to both leaf neighborhoods; labels 6–9 are exclusive.
const K=[0,1,2,3,4,5];
for(const A of pairs(K.concat([6,7])))for(const C of pairs(K.concat([8,9]))){
 const I=x=>K.includes(x),yesA=x=>A.includes(x),yesC=x=>C.includes(x);
 const t=K.filter(x=>!yesA(x)&&!yesC(x)).length;
 const s=A.filter(x=>!I(x)||yesC(x)).length+C.filter(x=>!I(x)).length;
 a.equal(s,4-K.length+t);survivorIdentityChecks++;
}
console.log(JSON.stringify({T,phi:f,disjointProofChecks,fullWidthChecks,fiveChecks,survivorIdentityChecks}));
console.log('R40-13-WING-TRANSFER-PASS');
