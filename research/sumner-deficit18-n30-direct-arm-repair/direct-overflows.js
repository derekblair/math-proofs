"use strict";
const assert=require("node:assert/strict");
const modes=[
 {name:"B13 depth3",Q:57,i:3,b:13,U:24,r:1,s:0},
 {name:"B14 depth2 / v-inleaf",Q:57,i:2,b:14,U:26,r:1,s:0},
 {name:"B15 depth1",Q:57,i:1,b:15,U:28,r:1,s:0},
 {name:"B14 depth1 extra p-outleaf",Q:57,i:1,b:14,U:26,r:2,s:0},
 {name:"B14 depth1 extra v-outleaf from X",Q:57,i:1,b:14,U:26,r:1,s:1},
 {name:"B14 depth1 reserve removed sink",Q:56,i:1,b:14,U:26,r:1,s:0},
];
const a=12, tri=x=>x*(x+1)/2;
const stats=[];
for(const {name,Q,i,b,U,r,s} of modes){
 const C=U+i, m0=Math.ceil((Q-1)/2);
 let margin=Infinity, cases=0, abstract=0, low=0;
 function verify(m,x,q,o){
  for(let qi=0;qi<=Math.min(a,q);qi++)for(let xo=0;xo<=Math.min(r,x-q);xo++)
   if(qi+xo+s<=x&&a-qi<=m-1-o&&i-1+r-xo<=o&&C+a-qi+r-xo<=m)return;
  throw Error(JSON.stringify({name,Q,i,b,U,r,s,m,x,q,o}));
 }
 for(let m=m0;m<=Q-1;m++){
  const x=Q-1-m;
  if(s&&x===0)continue; // This is exactly the removed-sink mode below it.
  if(m<C){
   assert(name==="B15 depth1"&&m===28);
   // Trim one nonroot leaf, place B14, restore in the full regular host.
   assert(m-1>=26&&28>13+2&&m-b>=a&&m-b-1>=1); continue;
  }
  if(m===C){
   assert(r===1&&s===0&&x>=a+1);
   if(m===28){
    assert.equal(x,28); assert(tri(x)>x+(m-1)*(a-1));
   } else {
    assert.equal(m,29); assert.equal(x,27);
    const Bmin=Math.ceil((tri(x)-m*(a-1))/(x-a+1));
    assert.equal(Bmin,4); assert.equal(2*(m-x)+1,5);
    assert(tri(x)>2*x+(m-2)*(a-1));
   }
   for(let q=a;q<x;q++)for(let o=q-1;o<m;o++){verify(m,x,q,o);low++;}
   continue;
  }
  if(m<C+a){
   const save=C+a-m;
   const G=tri(x)-m*(save-1)-tri(a-save)-Math.max(0,2*i-3)*Math.max(0,i-save);
   assert(G>0);
   margin=Math.min(margin,G);cases++;
   const capQ=(m===28&&r===2)?x-1:x;
   if(capQ!==x)assert(tri(x)>x+(m-1)*(save-1));
   for(let q=save;q<=capQ;q++)for(let o=Math.max(i-1,q-1);o<m;o++){
    if(m-1-o+q<a)continue;
    verify(m,x,q,o);abstract++;
   }
  } else {
   assert(m>(2*a-1)+(2*(i-1+r)-1));
   for(let q=0;q<=x;q++)for(let o=i-1+r;o+a<m;o++){verify(m,x,q,o);abstract++;}
  }
 }
 stats.push({name,Q,i,b,U,r,s,midScoreRows:cases,leastGap:margin,extremalRows:low,allocationChecks:abstract});
}
const caps=[0,1,2,4,6,8,10,12,14,16,18,20,22,24,26,28,31,41];
const exceptions=[];let positive=0;
function visit(e,r,last,slots,orders){
 if(!r){
  positive++;let used=0;
  for(const b of orders){
   if(used+caps[b]>12+e){exceptions.push([e,orders]);break;}
   used+=b;
  }
  return;
 }
 if(!slots)return;
 for(let c=Math.min(r,last);c>=1;c--)visit(e,r-c,c,slots-1,[...orders,c+1]);
}
for(let e=1;e<=16;e++)visit(e,e,e,12,[]);
assert.equal(positive,900);
assert.deepEqual(exceptions,[[13,[14]],[14,[15]],[15,[16]],[15,[15,2]],[16,[17]],[16,[16,2]]]);
console.log(JSON.stringify({stats,positive,exceptions}));
console.log("D18-N30-DIRECT-OVERFLOW-ARITHMETIC-PASS");
