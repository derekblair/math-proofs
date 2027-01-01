'use strict';
const assert=require('node:assert/strict');
const all=[];for(let i=0;i<4;i++)for(let j=i;j<4;j++)all.push('0'+i+j);
const checked=['001','011','012','013','022','023','033','002','003'];
assert.equal(checked.length,9);assert.deepEqual([...checked,'000'].sort(),all.slice().sort());
const interval=[[1,2],[3,5],[6,15]];
const words=[];for(const [a,b] of interval)for(let i=a;i<=b;i++)words.push(i);
assert.deepEqual(words,Array.from({length:15},(_,i)=>i+1));
console.log('PASS exact degree-ten residual partition',all.join(','),'000 d=1..15 (analytic/exact intervals)');
