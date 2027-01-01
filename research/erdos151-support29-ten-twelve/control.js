"use strict";
const a=require("node:assert/strict");
const r=[];
for(let p=3;p<=29;p++)for(let D=0;D<=Math.floor(p/2);D++)for(let c=0;c<=8;c++)
 if(c>=p&&c>=3*p-2*D){a(D>0&&10-c<4);r.push([p,D,c]);}
a.deepEqual(r,[[3,1,7],[3,1,8],[4,2,8]]);
for(let d=9;d<=12;d++)for(let overlap=13-d;overlap<=4;overlap++)a(d-6-(4-overlap)>=3);
a.equal(12+12-4-5,15);a.equal(62-15,47);a(12-1-4+12-8<2*6);
console.log("integer profiles",JSON.stringify(r));
console.log("general anti-pool, deletion, and combined-degree inequalities: PASS");
