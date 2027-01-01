'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
function read(path){
 const raw=fs.readFileSync(path,'utf8'), items=raw.split('\n').filter(l=>l.startsWith('{"w":')).map(JSON.parse);
 assert.equal(items.length,112);assert.equal(new Set(items.map(x=>x.w)).size,112);
 return items;
}
const old=read(process.argv[2]), news=read(process.argv[3]);
const diff=[];
for(const [i,x] of news.entries()){
 const y=old[i];
 assert.equal(x.w,y.w);
 assert.deepEqual(x.prior,y.prior);
 assert(x.allowed.every(z=>y.allowed.includes(z)));
 if(x.allowed.length<y.allowed.length)diff.push({w:x.w,prior:y.allowed,allowed:x.allowed});
}
assert.deepEqual(diff.filter(x=>!x.allowed.length).map(x=>x.w),['002323','122330']);
assert.deepEqual(diff.filter(x=>x.allowed.length).map(x=>x.w),['002030','200230','202030','222330']);
for(const x of diff)console.log(JSON.stringify(x));
console.log('PASS exact refinement of unchanged 112-word ledger');
