"use strict";
const fs=require("node:fs"),cp=require("node:child_process"),crypto=require("node:crypto");
const hash=s=>crypto.createHash("sha256").update(s).digest("hex");
const assert=(p,m)=>{if(!p)throw Error(m)};
assert(process.argv.length===4,'usage: node REPLAY.js GENERATOR.js SOLVER.js');
const gen=fs.readFileSync(process.argv[2],'utf8'), sol=fs.readFileSync(process.argv[3],'utf8');
console.log(JSON.stringify({node:process.version,generator:hash(gen),solver:hash(sol),host:63}));
const r=cp.spawnSync(process.execPath,["--max-old-space-size=900","-e",gen],{encoding:"utf8",maxBuffer:64*1024*1024});
assert(r.status===0,"generator failure "+r.status+" "+r.signal+" "+r.stderr);
const counts={2:283664,3:14455,4:1435,5:143,6:15,7:3}, I={2:4,3:10,4:81,5:402,6:2197,7:11244};
const jobs=[],seen=new Set(),ledger={};
let pending=[],work=0;function flush(){if(pending.length)jobs.push(pending.join("\n")+"\n");pending=[];work=0;}
for(const row of r.stdout.trim().split("\n")){
 const {t,s}=JSON.parse(row),e=15-t,key=s.join("|");
 assert(I[e]&&!seen.has(key),"unexpected/duplicate outward word "+e);
 seen.add(key);ledger[e]=(ledger[e]||0)+1;
 if(work+I[e]>24000)flush();
 pending.push(row);work+=I[e];
}
flush();
for(const [e,n] of Object.entries(counts))assert(ledger[e]===n,"outward ledger "+e);
console.log(JSON.stringify({outwardSHA256:hash(r.stdout),outward:ledger,shards:jobs.length,generator:JSON.parse(r.stderr.trim())}));
let next=0;const results=[];
function one(i){return new Promise((resolve,reject)=>{
 const p=cp.spawn(process.execPath,["--max-old-space-size=512","--stack-size=2048","-e",sol],{stdio:["pipe","pipe","pipe"]});
 let out="",err="";
 p.stdout.setEncoding("utf8").on("data",s=>out+=s);p.stderr.setEncoding("utf8").on("data",s=>err+=s);
 p.on("error",reject);p.stdin.on("error",reject);p.stdin.end(jobs[i]);
 p.on("close",(code,signal)=>{
  if(code!==0)return reject(Error("worker "+i+" "+code+" "+signal+" "+err+" "+out));
  try{const x=JSON.parse(out.trim()); console.log(JSON.stringify({shard:i,inputSHA256:hash(jobs[i]),...x}));resolve(x);}catch(e){reject(e);}
 });
})}
async function lane(){for(;;){const i=next++;if(i>=jobs.length)return;results[i]=await one(i);}}
(async()=>{
 await Promise.all([lane(),lane()]);
 const joined={total:0,comparisons:0,raw:{},closedWidth:{},seats:{},checked:{},unclosed:[]};
 for(const out of results){
  assert(JSON.stringify(out.inward)===JSON.stringify(I),"inward count");
  joined.total+=out.total;joined.comparisons+=out.comparisons;
  joined.unclosed.push(...out.unclosed);
  for(const [e,n] of Object.entries(out.raw))joined.raw[e]=(joined.raw[e]||0)+n;
  for(const [e,s] of Object.entries(out.stats)){
   joined.seats[e]=(joined.seats[e]||0)+s.count;joined.checked[e]=(joined.checked[e]||0)+s.checked;
   for(const [h,n] of Object.entries(s.widths))joined.closedWidth[h]=(joined.closedWidth[h]||0)+n;
  }
 }
 for(const [e,n] of Object.entries(counts))assert(joined.raw[e]===n&&joined.seats[e]===n*I[e],"joined ledger");
 assert(joined.total===1519614&&joined.total===joined.unclosed.length+Object.values(joined.closedWidth).reduce((a,b)=>a+b,0),"final count");
 console.log(JSON.stringify(joined));
 console.log(joined.unclosed.length?"SUMNER-D17-HOST63-POSITIVE-WIDTH6-RESIDUAL":"SUMNER-D17-HOST63-POSITIVE-WIDTH6-PASS");
})().catch(e=>{console.error(e);process.exitCode=1});
