"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),
 hash=require("node:crypto").createHash,path=require("node:path");
assert.equal(process.argv.length,3,"usage: node GROUP-PARTITION.js PINNED-REPLAY-DIRECTORY");
function read(name,sha){
 const f=fs.readFileSync(path.join(process.argv[2],name+".ndjson"));
 assert.equal(hash("sha256").update(f).digest("hex"),sha,name+" SHA-256");
 return f.toString("utf8").trimEnd().split("\n").map(JSON.parse);
}
const groups=read("GROUPS","904672f6d7676f0d9088ee4993b2c9bf9859574f4fb1eddc6539a6820e37dd46"),
 refined=read("REFINE-ALL","c6b3764632fff54404b169c6b97bdb0ceb0c88a0b685dcf06e0b03a48453b3c3"),
 literals=read("LITERALS","5fd4cbcf0874cbd5c25e313d24a5a3c18f17e759247b70351933cd25e18c55cc");
function mass(x){
 const [b,,,c]=x;
 return Math.max(b-1-c.reduce((s,y)=>s+y[0],0),...c.map(mass));
}
const P={},M={},keys=new Set();let j=0;
for(const row of groups){
 const key=JSON.stringify(row.p);
 assert.ok(!keys.has(key));keys.add(key);
 const m=Math.max(...row.p.map(mass));assert.ok(m>=1&&m<=10);
 M[m]=(M[m]||0)+row.weight;
 let c=row.cert,kind="first";
 if(!c){
  const row2=refined[j];
  assert.deepEqual([row2.priorIndex,row2.p,row2.k,row2.weight],[j,row.p,row.k,row.weight]);j++;
  c=row2.cert;kind=c?"refined":"literal";
 }
 let lane=m>=8?"host51Recheck":"downwardTransfer";
 if(c){assert.ok(c.h>=3&&c.h<=6);if(m<=7)assert.ok(m+c.h<=13);}
 else {assert.equal(lane,"downwardTransfer");lane="host51Literal";}
 const z=P[lane+"-"+kind]??={groups:0,weight:0};
 z.groups++;z.weight+=row.weight;
}
assert.equal(j,refined.length);assert.equal(keys.size,49253);assert.equal(literals.length,12536);
assert.deepEqual(P,{
 "host51Recheck-first":{groups:1044,weight:7856466},
 "downwardTransfer-first":{groups:46398,weight:5882271},
 "downwardTransfer-refined":{groups:1556,weight:158208},
 "host51Literal-literal":{groups:255,weight:12536}
});
assert.equal(Object.values(P).reduce((s,z)=>s+z.weight,0),13909481);
for(let h=3;h<=6;h++)for(let l=0;l<=h-2;l++)for(let m=1;m+h<=13;m++){
 const r=h-2-l,ext=16-l;
 assert.ok(ext>=6);
 assert.ok(2*Math.max(0,m-2)+2*r+1<=2*ext-12);
}
console.log(JSON.stringify({rows:keys.size,partition:P,negativeMassWeights:M,weight:13909481}));
