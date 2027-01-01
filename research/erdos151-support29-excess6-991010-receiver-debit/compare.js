'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
function read(path,n){
 const rows=fs.readFileSync(path,'utf8').split('\n').filter(l=>l.startsWith('{"w":')).map(JSON.parse);
 assert.equal(rows.length,n); assert.equal(new Set(rows.map(x=>x.w)).size,n);
 return rows;
}
const old=new Map(read(process.argv[2],112).map(o=>[o.w,o]));
let removed=0;
const changes=[];
for(const x of read(process.argv[3],28)){
 const prev=old.get(x.w);assert(prev);
 assert.deepEqual(x.prior,prev.prior);
 assert(x.allowed.length>0&&x.allowed.every(k=>prev.allowed.includes(k)));
 if(x.allowed.length<prev.allowed.length){
  const drop=prev.allowed.filter(k=>!x.allowed.includes(k));
  removed+=drop.length;changes.push(x.w);
  console.log(JSON.stringify({w:x.w,removed:drop,remaining:x.allowed}));
 }
}
assert.deepEqual(changes,['000030','000230','002030','002200','200020','200030','202300','300000','300020']);
console.log('PASS exact Q-path predecessor comparison:',changes.length,'words clipped,',removed,'word-shape options removed, no whole word');
