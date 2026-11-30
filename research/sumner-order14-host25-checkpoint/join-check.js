"use strict";
const fs=require("node:fs"),z=require("node:zlib");
const B=JSON.parse(z.gunzipSync(Buffer.from(fs.readFileSync("LOW25-REPLAY.json.gz.b64","utf8"),"base64")));
const read=n=>JSON.parse(fs.readFileSync(n,"utf8").split("\n").slice(1).join("\n"));
const G=read("SAMPLE-REPLAY.log"), H=read("SINK4-REPLAY.log"), F=read("FIXTURE-REPLAY.log");
const first=new Set(B.first.map(x=>x.key)),solved=new Set(G.result.map(x=>x.key)),left=new Set(G.left);
if(first.size!==160||solved.size!==131||left.size!==29||[...solved].some(k=>!first.has(k)||left.has(k))||
   [...left].some(k=>!first.has(k)))throw Error("sample partition");
const four=new Set(H.rows.map(x=>x.k)), extras=G.left.filter(k=>four.has(k));
if(extras.length!==9||G.checked!==16844||F.found!==2080||F.limit.length||F.exhausted.length||
   B.endedMisses[0]!==284||B.endedMisses[1]!==129||B.added!==104942||B.checked!==1379688||B.star.length!==1||
   B.certSHA!=="26bff8f1970d1b2b8fe69a26d3ad73922309b0f6c9e93d66ced3a30634380bde"||
   B.missSHA!=="3ab2b9e445df68400ba363ee6971c30ada3b532e83eac06e37bb3a0374d2848b")throw Error("full counters");
const low25=B.p.counts[0]+B.p.counts[1]-284-129-1+G.result.length+extras.length;
if(low25!==1775353)throw Error("low total");
console.log(JSON.stringify({low25,aggregateLowerBound25:low25+269381+891682+2173552,lowNonstarNotCertified:273,
 sampleFourExtraKeys:extras,knownObstructions:1}));
