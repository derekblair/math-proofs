"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const rows=JSON.parse(fs.readFileSync(path.join(__dirname,"ROSTER.json"),"utf8"));
function partitions(k,m=4){
 if(k===0)return [[]];
 return Array.from({length:Math.min(k,m)},(_,j)=>j+1).flatMap(i=>partitions(k-i,i).map(v=>[i,...v]));
}
function scope(n){return rows.filter(a=>a.excess.reduce((x,y)=>x+y)===n).map(a=>a.excess.join(",")).sort();}
assert.equal(rows.length,14);
for(const n of [4,6])assert.deepEqual(scope(n),partitions(n).map(x=>x.join(",")).sort());
for(const a of rows){
 const b=fs.readFileSync(path.join(__dirname,"..",a.path));
 const sha=crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");
 assert.equal(sha,a.git_blob,a.path);
}
console.log("5 surplus-four and 9 surplus-six partitions; all 14 pinned exclusion sources matched.");
