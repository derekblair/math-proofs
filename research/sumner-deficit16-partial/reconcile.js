'use strict';
const fs=require('fs');
const eq=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw new Error(JSON.stringify([a,b]));};
const read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
const atlas=read('atlas-inventory.log'), compact=read('partial-arithmetic.log');
const finite=read('finite.log'), outward=read('outward.log'), old=read('outward-old.log');
const r=[...outward.misses]; for(let i=0;i<=11;i++)r[i]=Math.min(r[i],old.residual[i]);
eq(r.slice(0,13),[0,0,0,0,0,0,0,0,3,15,143,1435,40415]);
eq([outward.related[14],outward.center[14],outward.arm[14],outward.misses[14]],[213828802,13873864,197614403,2340535]);
eq(outward.center[14]+outward.arm[14]+outward.misses[14],outward.related[14]);
eq(finite.filter(x=>x.k===16).map(x=>[x.n,x.strict]),[[31,'4485531429'],[30,'4485531426'],[29,'4485531393'],[28,'4485531171']]);
eq(finite.find(x=>x.k===15&&x.n===27).strict,'850786101');
eq(atlas.windowReversal,'20599520');
eq(atlas.windowAbsolute,'41196532');
eq(atlas.windowFixed,'2508');
eq([compact.structural,compact.zeroOut,compact.lowerResidual,compact.cap28,compact.cap27],
 ['2322512160','2340535','200214','545626220','645637524']);
for(const [n,key,res] of [[31,'stable',compact.cap28],[30,'order30',compact.cap28],[29,'order29',compact.cap27]]){
 const total=BigInt(finite.find(x=>x.k===16&&x.n===n).strict)+1051052640n;
 const residual=BigInt(res)+BigInt(compact.zeroOut)+BigInt(compact.lowerResidual);
 eq(String(total-residual),compact[key]);
 console.log(n,'classes at least',String(total-residual),'of',String(total),'unresolved at most',String(residual));
}
console.log('SUMNER DEFICIT16 PARTIAL REPLAY PASS');
