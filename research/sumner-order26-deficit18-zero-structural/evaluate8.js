"use strict";
const fs=require('node:fs'),G=require('./group-8.js'),assert=require('node:assert/strict');
const H=Number(process.argv[2]), j=Number(process.argv[3]), k=Number(process.argv[4]);
assert.ok(H===49||H===51||H===53);assert.ok(j>=0&&j<k);
const parse=([b,l,d,pos])=>({b,l,d,pos:pos.map(parse)}), leaf={b:1,l:1,d:0,pos:[]};
const data=fs.readFileSync('GROUPS-H7.ndjson','utf8').trim();
let pass=0n,miss=0n,count=0,checks=0;
const rows=data?data.split('\n').map(JSON.parse):[];rows.sort((a,b)=>Number(b.w)-Number(a.w));
for(let i=j;i<rows.length;i+=k){
 const row=rows[i], w=BigInt(row.w), x=G.run([leaf,...row.p.map(parse)],8);count++;
 if(x){assert.equal(x.h+x.L+x.R,H);pass+=w;checks+=x.models;console.log(JSON.stringify({index:i,result:"pass",...row,...x}));}
 else{miss+=w;console.log(JSON.stringify({index:i,result:"open",...row}));}
}
console.log(JSON.stringify({n:(H+3)/2,count,pass:String(pass),miss:String(miss),checks,shard:j,total:k}));
