"use strict";
const fs=require("node:fs"),z=require("node:zlib");
const raw=JSON.parse(z.gunzipSync(fs.readFileSync("FULL-COMPACT-ROSTER.json.gz")));
const read=n=>JSON.parse(fs.readFileSync(n,"utf8"));
const S=read("KNOWN-SKIPS.json"), X=read("PHASE1.json"), Y=read("PHASE2.json"), Z=read("STRUCTURAL-REPLAY.json");
const R=new Map(raw.first);
function partition(all, left,right){
 const A=new Set(all), L=new Set(left), T=new Set(right);
 if(A.size!==all.length||L.size!==left.length||T.size!==right.length||
    L.size+T.size!==A.size||[...L].some(q=>!A.has(q)||T.has(q))||[...T].some(q=>!A.has(q)))throw Error("bad partition");
}
if(R.size!==413||raw.star.length!==1||raw.endedMisses[0]!==284||raw.endedMisses[1]!==129||raw.added!==104942||raw.checked!==1379688||
 raw.p.counts[0]!==66111||raw.p.counts[1]!==1709516||
 raw.certSHA!=="26bff8f1970d1b2b8fe69a26d3ad73922309b0f6c9e93d66ced3a30634380bde"||
 raw.missSHA!=="3ab2b9e445df68400ba363ee6971c30ada3b532e83eac06e37bb3a0374d2848b")throw Error("wrong roster");
if([...R.values()].filter(x=>x===0).length!==284||[...R.values()].filter(x=>x===1).length!==129)throw Error("degree histogram");
if(S.skipped.length!==143||S.additionalR4.length!==3||X.local.length!==209||Y.wide.length!==41||Z.witnesses.length!==20||Z.left.length)throw Error("partition totals");
const tail=[...X.local.map(x=>x.key),...X.pending];
partition([...R.keys()],S.skipped,tail);
partition(tail,X.local.map(x=>x.key),X.pending);
partition(X.pending,Y.wide.map(x=>x.key),Y.left);
partition(Y.left,Z.witnesses.map(x=>x.key),Z.left);
const counts=Z.witnesses.reduce((a,b)=>(a[b.W[0].type]=(a[b.W[0].type]??0)+1,a),{});
if(counts["modified-spoke"]!==3||counts["polarized-long-spine"]!==1||
  !Z.witnesses.find(x=>x.key===1904485524608&&x.W.some(r=>r.type==="polarized-long-spine"&&r.v.length===8&&r.L===3&&r.R===3))||
  X.local.reduce((a,b)=>a+b.checked,0)!==5491||
  Y.wide.reduce((a,b)=>a+b.checked,0)!==41*1343)throw Error("certificate totals");
const u=raw.p.counts[0]+raw.p.counts[1]-1,v=u+269381+891682+2173552;
console.log(JSON.stringify({universally25_low:u,pureStarObstructions:1,universally25_allAtLeast:v,uncertifiedNonstarElsewhere:5300255-v-1,counts}));
