const cp=require("node:child_process"),fs=require("node:fs"),crypto=require("node:crypto");
const hash=s=>crypto.createHash("sha256").update(s).digest("hex");
const assert=(b,s)=>{if(!b)throw Error(s)};
assert(process.argv.length===4,"usage: node replay.js generator.js solver.js");
const gen=fs.readFileSync(process.argv[2],"utf8"), sol=fs.readFileSync(process.argv[3],"utf8");
console.log(JSON.stringify({node:process.version,generatorSHA:hash(gen),solverSHA:hash(sol),target:28,host:53}));
const g=cp.spawnSync(process.execPath,["--max-old-space-size=768","-e",gen],{encoding:"utf8",maxBuffer:12*1024*1024});
assert(g.status===0,"generator "+g.stderr);
const I={3:16,4:36,5:64,6:440,7:2232}, O={3:14455,4:1435,5:143,6:15,7:3};
let rows=[],weight=0;const batches=[],seen=new Set(),raw={};
function seal(){if(rows.length)batches.push(rows.join("\n")+"\n");rows=[];weight=0;}
for(const row of g.stdout.trim().split("\n")){
 const {t,s}=JSON.parse(row),e=15-t;
 const key=s.join("|");assert(I[e]&&!seen.has(key),"raw outward");
 seen.add(key);raw[e]=(raw[e]||0)+1;
 if(weight+I[e]>20000)seal();
 rows.push(row);weight+=I[e];
}
seal();
assert(JSON.stringify(raw)===JSON.stringify(O),"global outward counts");
console.log(JSON.stringify({inputSHA:hash(g.stdout),batches:batches.length,raw,report:JSON.parse(g.stderr)}));
let next=0;const all=[];
function run(i){return new Promise((resolve,reject)=>{
 const p=cp.spawn(process.execPath,["--max-old-space-size=512","--stack-size=2048","-e",sol]);
 let o="",e="";
 p.stdout.setEncoding("utf8").on("data",z=>o+=z);p.stderr.setEncoding("utf8").on("data",z=>e+=z);
 p.on("error",reject);p.stdin.on("error",reject);p.stdin.end(batches[i]);
 p.on("close",(status,signal)=>{
  if(status!==0)return reject(Error("worker "+i+" "+signal+" "+e+" "+o));
  try{const x=JSON.parse(o.trim());console.log(JSON.stringify({batch:i,inputSHA:hash(batches[i]),...x}));resolve(x)}catch(err){reject(err)}
 });
});}
async function lane(){for(;;){const i=next++;if(i>=batches.length)return;all[i]=await run(i);}}
(async()=>{
 await Promise.all([lane(),lane()]);
 let total=0, comparisons=0;const widths={},eCount={},eChecks={},unclosed=[];
 for(const r of all){total+=r.total;comparisons+=r.comparisons;unclosed.push(...r.unclosed);
  for(const [e,x] of Object.entries(r.stats)){
    eCount[e]=(eCount[e]||0)+x.count;eChecks[e]=(eChecks[e]||0)+x.checked;
    for(const [h,n] of Object.entries(x.widths))widths[h]=(widths[h]||0)+n;
  }
 }
 for(const e in I)assert(eCount[e]===I[e]*O[e],"row "+e);
 assert(total===305388&&total===Object.values(widths).reduce((a,b)=>a+b,0)+unclosed.length,"ledger");
 console.log(JSON.stringify({total,comparisons,widths,eCount,eChecks,unclosed}));
 console.log(unclosed.length?"DEFICIT17-N28-MISSING-PREDECESSOR-WIDTH6-RESIDUAL":"DEFICIT17-N28-MISSING-PREDECESSOR-HOST53-PASS");
})().catch(e=>{console.error(e);process.exitCode=1});
