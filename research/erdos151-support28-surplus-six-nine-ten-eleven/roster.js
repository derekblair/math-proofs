'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs');
const log=fs.readFileSync(0,'utf8'), S=new Set();
for(const m of log.matchAll(/^([0-7]) statuses (\d*) packet mode 0 raw /gm)){
 const f=+m[1], w=m[2].split('').map(Number), a=Array.from({length:3},(_,j)=>(f>>j&1)?w.shift():0);
 assert.equal(w.length,0);assert(a.every(i=>[0,2,3,4].includes(i)));
 const k=a.join('');assert(!S.has(k));S.add(k);
 const code=m[2],prefix=f+' statuses '+code;
 for(let i=0;i<2;i++)assert.equal(log.split('\n').filter(l=>l.startsWith(prefix+' completion mode '+i+' ')).length,1);
}
for(let i=0;i<64;i++)assert(S.has(Array.from({length:3},(_,j)=>[0,2,3,4][i>>(2*j)&3]).join('')));
for(let j=0;j<8;j++)assert(log.includes('PASS scoped packet and typed completion replay '+j+'\n'));
for(const l of log.split('\n'))if(l.includes(' completion mode ')){
 const q=JSON.parse(l.slice(l.indexOf('{')));assert.equal(q.cap,0);assert.equal(q.whole,0);assert(q.max<=28);
}
console.log('PASS all 64 internal labeled edge status words');
