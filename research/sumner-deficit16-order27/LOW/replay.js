"use strict";
const fs=require("node:fs"), cp=require("node:child_process"), crypto=require("node:crypto");
const hash=s=>crypto.createHash("sha256").update(s).digest("hex");
const assert=(x,message)=>{if(!x)throw Error(message)};
assert(process.argv.length===4,"usage: node replay.js positive.js outward-literals.js");
const rawSolver=fs.readFileSync(process.argv[2],"utf8");
const generator=process.argv[3];
const digest="4d135847ddaa1051e526172a64b4e00be8266ab4765a6ff039ab6df15c532493";
assert(hash(fs.readFileSync(generator))===digest,"pinned generator digest");
assert(hash(rawSolver)==="20984c6035d3c6793699bced128602f6d454024a085fcdc0df72682aad8ebefc","pinned solver digest");
console.log(JSON.stringify({generatorSHA256:digest,solverSHA256:hash(rawSolver),node:process.version}));
const input=cp.spawnSync(process.execPath,["--max-old-space-size=768",generator,"12"],{encoding:"utf8",maxBuffer:24*1024*1024});
assert(input.status===0,"generator: "+input.signal+" "+input.stderr);
assert(hash(input.stdout)==="be8f39255f10ae3b3e431cfe19b0137eb3f3fb34b44e9965781f50d8e8826872","exact outward word stream digest");
const counts={2:40415,3:1435,4:143,5:15,6:3}, inward={2:7,3:26,4:99,5:544,6:2770};
const seen=new Set(), ledger={}, jobs=[]; let pending=[],cost=0;
for(const row of input.stdout.trim().split("\n")){
 const v=JSON.parse(row),e=14-v.t,key=v.s.join("|");
 assert(inward[e]!==undefined&&!seen.has(key),"unexpected/duplicate outward word");
 seen.add(key);ledger[e]=(ledger[e]||0)+1;
 if(cost+inward[e]>16000&&pending.length){jobs.push(pending.join("\n")+"\n");pending=[];cost=0;}
 pending.push(row);cost+=inward[e];
}
if(pending.length)jobs.push(pending.join("\n")+"\n");
for(const [e,n] of Object.entries(counts))assert(ledger[e]===n,"outward ledger");
console.log(JSON.stringify({outwardSHA256:hash(input.stdout),outward:ledger,shards:jobs.length,producer:JSON.parse(input.stderr.trim())}));
const start=rawSolver.indexOf("function outcome(){"), finish=rawSolver.indexOf("const reportProgress=",start);
assert(start>=0&&finish>start,"shard adaptation anchors");
const worker=rawSolver.slice(0,start)+`
function outcome(){
 if(total!==Object.entries(raw).reduce((a,[e,v])=>a+v*incoming[e].length,0)
    ||tail!==(raw[5]||0)*6+(raw[6]||0)*42)throw Error("Shard roster reconciliation");
 return {total,comparisons,raw,stats,inward:Object.fromEntries(Object.entries(incoming).map(([e,v])=>[e,v.length])),unclosed,tail,tailChecks,tailUnclosed};
}
`+rawSolver.slice(finish);
let next=0;const results=[];
function one(i){return new Promise((resolve,reject)=>{
 const p=cp.spawn(process.execPath,["--max-old-space-size=512","--stack-size=2048","-e",worker],{stdio:["pipe","pipe","pipe"]});
 let out="",err="";
 p.stdout.setEncoding("utf8").on("data",s=>out+=s);p.stderr.setEncoding("utf8").on("data",s=>err+=s);
 p.on("error",reject);
 p.on("close",(status,signal)=>{
   if(status!==0)return reject(Error("shard "+i+": "+status+" "+signal+" "+err+" "+out));
   try{const r=JSON.parse(out.trim()); console.log(JSON.stringify({shard:i,inputSHA256:hash(jobs[i]),...r}));resolve(r);}catch(e){reject(e);}
 });
 p.stdin.on("error",reject);p.stdin.end(jobs[i]);
})}
async function lane(){for(;;){let i=next++;if(i>=jobs.length)return;results[i]=await one(i);}}
(async()=>{
 await Promise.all([lane(),lane()]);
 const joined={total:0,comparisons:0,tail:0,tailChecks:0,raw:{},widths:{},seats:{},checked:{}};
 for(const r of results){
   for(const k of ["total","comparisons","tail","tailChecks"])joined[k]+=r[k];
   assert(!r.unclosed.length&&!r.tailUnclosed.length,"unclosed");
   for(const [e,n] of Object.entries(r.raw))joined.raw[e]=(joined.raw[e]||0)+n;
   for(const [e,s] of Object.entries(r.stats)){
     assert(s.unclosed===0,"unclosed positive");
     joined.seats[e]=(joined.seats[e]||0)+s.count;joined.checked[e]=(joined.checked[e]||0)+s.checked;
     for(const [h,n] of Object.entries(s.widths))joined.widths[h]=(joined.widths[h]||0)+n;
   }
 }
 for(const [e,n] of Object.entries(counts))assert(joined.raw[e]===n&&joined.seats[e]===n*inward[e],"joined ledger");
 assert(joined.total===350842&&joined.comparisons===728850&&joined.tail===216&&joined.tailChecks===432,"joined expected totals");
 assert(JSON.stringify(joined.widths)===JSON.stringify({3:338299,4:12383,5:160}),"width ledger");
 console.log(JSON.stringify(joined));
 console.log("SUMNER-N27-HOST51-POSITIVE-AND-STRUCTURAL-EXACT-PASS");
})().catch(e=>{console.error(e);process.exitCode=1});
