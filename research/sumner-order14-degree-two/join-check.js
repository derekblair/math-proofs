"use strict";
const F=require("node:fs").readFileSync("CORE-REPLAY.log","utf8").split("\n").slice(1).join("\n");
const [p,r]=F.trim().split("\n}\n{");
const P=JSON.parse(p+"\n}"), R=JSON.parse("{"+r);
const count=t=>Object.entries(P.hist).reduce((x,[k,y])=>x+(k<=t?y:0),0);
if(P.pop.strict!==2320706||count(25)!==2173552||count(26)!==2295097||P.miss26!==25609||
   R.added!==25609||R.misses!==0||R.checked!==140916||
   R.certSHA!=="8dfc3ff2e74ad002803bb2b77a09b0383450e40afe3e1ee42418b03e9a80ead4"||
   Object.values(R.histCore).reduce((x,y)=>x+y,0)!==R.added||
   count(26)+R.added!==P.pop.strict)throw Error("scope mismatch");
console.log(JSON.stringify({strictTwoAt26:P.pop.strict,maxAtLeastTwoAt26:P.pop.strict+1203922,holdoutModelPairs:R.checked}));
