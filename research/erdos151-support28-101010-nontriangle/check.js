'use strict';
const f=require('node:fs'),a=require('node:assert/strict');
for(const [name,words] of [['1-word2.complete.log',['2']],['1-word3.complete.log',['3']],['1-word4.complete.log',['4']],['path.complete.log',['22','23','24','33','34','44']]]){
 const l=f.readFileSync(name,'utf8');
 for(const m of [0,1]){
  const seen=[];
  for(const r of l.matchAll(/^([13]) statuses (\d+) completion mode (\d) (.*)$/gm))if(+r[3]===m){
   const o=JSON.parse(r[4]);a.equal(o.cap,0);a.equal(o.whole,0);a(o.max<=25);seen.push(r[2].split('').sort().join(''));
  }
  a.deepEqual(seen.sort(),words);
 }
}
console.log('PASS both modes exclude three one-edge and six two-edge-path status words');
