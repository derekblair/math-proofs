'use strict';
const a=require('node:assert/strict'),fs=require('node:fs');
const inputs=process.argv.slice(2);
a.equal(inputs.length,5);
let words=0,checks=0;const hist={};
for(const [i,f] of inputs.entries()){
 const v=JSON.parse(fs.readFileSync(f));
 a.equal(v.count,[1403,683,683,683,682][i]);
 a.equal(v.count,v.pass);
 a.equal(v.open.length,0);
 const ss=i===0?{'4+4+4+4':{all:35,pass:35},'4+12':{all:1368,pass:1368}}:{'16':{all:v.count,pass:v.count}};
 a.deepEqual(v.byShape,ss);
 a.equal(v.passes.length,v.count);
 for(const x of v.passes) a.equal(x.R+x.h+x.L,65);
 words+=v.count;checks+=v.checks;
 for(const [k,n] of Object.entries(v.hist))hist[k]=(hist[k]??0)+n;
 console.log(JSON.stringify({shard:i,words:v.count,checks:v.checks,hist:v.hist}));
}
a.equal(words,4134);
a.equal(checks,3184163);
console.log(JSON.stringify({words,checks,hist}));
console.log('D18-N34-HOST65-ALL-RESIDUAL-LITERALS-PASS');
