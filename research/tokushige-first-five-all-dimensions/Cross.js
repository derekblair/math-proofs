"use strict";
const assert = require("node:assert/strict");
function hist(n) {
  const a = [];
  for(let x=0;x<=n;++x)for(let y=0;y<=n-x;++y)a.push([x,y,n-x-y]);
  return a;
}
const fact=[1]; for(let n=1;n<=16;++n)fact.push(n*fact[n-1]);
const mult = a => fact[a.reduce((s,n)=>s+n,0)]/a.reduce((p,n)=>p*fact[n],1);
const counts = Array.from({length:17},(_,n)=>hist(n).map(a=>[a,mult(a)]));
for(let k=0;k<=5;++k){
 const n=3*k+1, first=[k+1,k,k], total=3*mult(first), max=[0,0,0,0];
 for(const [m] of counts[n]){
  const bad=[0,0,0,0]; let mass=0;
  for(const [a,wa] of counts[m[0]])for(const [b,wb] of counts[m[1]]){
   for(let h=0;h<3;++h){
    const c=first.map((_,j)=>k+(j===h?1:0)-a[j]-b[j]);
    if(c.some(x=>x<0)) continue;
    assert.equal(c.reduce((s,v)=>s+v,0),m[2]);
    const w=wa*wb*mult(c); mass+=w;
    const second=a.map((x,j)=>x+b[(j+2)%3]+c[(j+1)%3]);
    for(let r=2;r<=5;++r)if(second.some(x=>x<k+1-r || x>k+r))bad[r-2]+=w;
   }
  }
  assert.equal(mass,total);
  for(let i=0;i<4;++i)max[i]=Math.max(max[i],bad[i]);
 }
 const margin=total-max.reduce((s,x)=>s+x,0);
 assert(margin>0);console.log(JSON.stringify({n,total,max,margin}));
}
let states=0, cases=0;
for(let x=-4;x<=5;++x)for(let y=-4;y<=5;++y){
 const s=[x,y,1-x-y]; const ok=a=>a.every(v=>-4<=v&&v<=5);
 if(!ok(s))continue;++states;
 for(const m of [3,6])for(const [h] of counts[m]){
  assert([0,1,2].some(r=>ok(s.map((v,j)=>v+h[(j+r)%3]-m/3))));
  ++cases;
 }
}
console.log(JSON.stringify({states,cases}));
