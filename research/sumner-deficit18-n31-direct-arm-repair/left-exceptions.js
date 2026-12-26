"use strict";
const assert=require("node:assert/strict");
// Standard cap receipt: U_b=b at b=1,2; U_b=2b−2 for 3≤b≤15.
const cap=b=>b<=2?b:2*b-2;
function remoteLeftOverflows(d,max=16) {
 const o=[];
 for(let b=1;b<max;b++)for(let i=1;b+i<=max;i++){
  const cost=cap(b)-b+Math.ceil(i/2);
  if(cost>d)o.push([b,i,cost,max-b-i]);
 }
 return o;
}
const a=remoteLeftOverflows(13),b=remoteLeftOverflows(12);
assert.deepEqual(a,[[15,1,14,0]]);
assert.deepEqual(b,[[13,3,13,0],[14,1,13,1],[14,2,13,0],[15,1,14,0]]);
// Direct certificate widths always total the host size, independently of lane masses.
for(let h=1;h<=17;h++)for(let nl=13;nl<31-h;nl++){
 const nr=31-h-nl;
 assert(nr>=1);
 assert.equal(h+(2*nl-1)+(2*nr+h-2),59);
}
// Three tail vertices with consecutive-forward arcs are either transitive or cyclic.
for(const e02 of [0,1]){
 const incomingEarlier=[0,1,e02+1];
 const needP=incomingEarlier.map((c,i)=>Math.ceil((56+i)/2)-c);
 if(e02===1)assert(needP[0]>=28&&needP[1]>=28);
 else assert.deepEqual(needP,[28,28,28]);
}
assert.equal(28-15,13);
assert.equal(29-1,28);
assert(56-1-13>=28);
const U=[0,1,2,4,6,8,10,12,14,16,18,20,22,24,26,28,31,41];
let positive=0;const high=[];
function visit(e,r,next,capSlots,orders){
 if(!r){
  positive++;
  let used=0;
  for(const k of orders){if(used+U[k]>13+e){high.push([e,orders]);break;}used+=k;}
  return;
 }
 if(!capSlots)return;
 for(let z=Math.min(r,next);z>=1;z--)visit(e,r-z,z,capSlots-1,[...orders,z+1]);
}
for(let e=1;e<=16;e++)visit(e,e,e,13,[]);
assert.equal(positive,907);
assert.deepEqual(high,[[14,[15]],[15,[16]],[16,[17]],[16,[16,2]]]);
console.log(JSON.stringify({n31:a,n30:b,positivePartitions:positive,positiveExceptions:high}));
console.log("D18-N31-TWO-LANE-RESTORATION-ARITHMETIC-PASS");
