"use strict";
const fs=require("node:fs");
function txt(n){const s=fs.readFileSync(n,"utf8");if(!s.startsWith("v24.22.3\n"))throw Error("runtime log");return s.slice(9);}
const [a,b]=txt("LOW-CORE-REPLAY.log").trim().split("\n}\n{");
const A=JSON.parse(a+"\n}"),B=JSON.parse("{"+b);
const S=JSON.parse(txt("LAST-NINE-REPLAY.log")),O=JSON.parse(txt("COUNT-ALL-REPLAY.log"));
const J=require("node:crypto").createHash("sha256").update(JSON.stringify(B.firstMisses)).digest("hex");
const Z=B.firstMisses.map(x=>x.key).sort((a,b)=>a-b),W=S.receipts.map(x=>x.key).sort((a,b)=>a-b);
const sum=(A)=>Object.entries(A).reduce((n,[k,m])=>n+(k<=26?m:0),0);
const n=A.population.counts[0]+A.population.counts[1],sp=sum(A.spine[0])+sum(A.spine[1]);
const one=S.receipts.find(x=>x.method==="Hall-no-tail");
if(A.population.underlying!==3159||A.population.counts[0]!==66111||A.population.counts[1]!==1709516||
   n!==1775627||sp!==1767871||A.residual!==7756||B.covered!==7747||B.missing[0]!==8||B.missing[1]!==1||
   B.certSHA!=="d80c4fec0436a1eff5cbf115c29cdf11a54a90320ee8ca77ba45b6fb6d8d0111"||
   J!==B.missSHA||J!==S.sourceSHA||B.checked!==89085||
   S.receipts.length!==9||S.miss.length||Z.join()!==W.join()||
   !one||one.host!==24||one.r!==4||one.spokes.join()!=="2,2,2,3"||
   S.receipts.filter(x=>x.method!=="Hall-no-tail").some(x=>x.h+x.L+x.R!==26)||
   S.receipts.reduce((n,x)=>n+(x.checked??0),0)!==5609||S.arithmetic.cyclic25MaxOutdegree!==12||
   sp+B.covered+9!==n||O.lowClasses!==String(n)||O.classes!==String(3524628+n))
 throw Error("full order14 audit");
console.log(JSON.stringify({classTotal:Number(O.classes),max0:A.population.counts[0],max1:A.population.counts[1],
 max2:2320706,max3:934541,maxAtLeast4:269381,lower:26,upper:26,lowModelPairs:B.checked+5609}));
