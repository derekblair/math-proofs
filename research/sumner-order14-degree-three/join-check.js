"use strict";
const fs=require("node:fs"), C=require("node:crypto");
function lf(n){const s=fs.readFileSync(n,"utf8");if(!s.startsWith("v24.22.3\n"))throw Error("unexpected log header");return s.slice(9);}
const [bs,cs]=lf("CORE-REPLAY.log").trim().split("\n}\n{");
const B=JSON.parse(bs+"\n}"), S=JSON.parse("{"+cs);
const L=JSON.parse(lf("LAST-TWO-REPLAY.log"));
const H=Object.entries(B.hist), counts=t=>H.filter(([n])=>Number(n)<=t).reduce((a,[,b])=>a+b,0);
const K=S.missHead.map(x=>x.key).sort(), T=L.records.map(x=>x.key).sort();
if(B.strict!==934541||counts(25)!==891682||counts(26)!==922434||
   S.added!==12105||S.miss!==2||S.checked!==80114||S.missHead.length!==2||
   C.createHash("sha256").update(JSON.stringify(S.missHead)).digest("hex")!==S.missSHA||
   S.sha!=="72cabcdbb81fef9826865262bc856b5b8356174be4f9dbadeecd873778a44005"||
   L.left||K.join()!==T.join()||L.records.some(x=>x.checked!==1343||x.h+x.L+x.R!==26)||
   counts(26)+S.added+L.records.length!==B.strict)throw Error("joint audit");
console.log(JSON.stringify({strictAt26:B.strict,atLeastThreeAt26:B.strict+269381,recorded26ModelChecks:S.checked+2*1343}));
