"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const rows=JSON.parse(fs.readFileSync(process.argv[2]??"../erdos-gyarfas-prime-eleven-nilpotent-ladder-covers/charts.json","utf8"));
const template={
 theta:[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],
 b1:[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],
 b2:[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]]
};
assert.deepEqual(rows.map(x=>x.name).sort(),Object.keys(template).sort());
const key=x=>x.join(",");
const gcd=(a,b)=>b?gcd(b,a%b):a;
for(const {name,D,d,w,top,bottom,rung} of rows){
 assert(D===16||D===32);
 const S=[],seen=new Set(),endpoints=new Map(),E=template[name];
 function path(W,u,v,x,y){
  assert.equal(W.length,D+1);
  for(let i=0;i<W.length;i++){
   if(i){
    const e=E.find(([a,b])=>a===W[i-1]&&b===W[i]||b===W[i-1]&&a===W[i]);assert(e);
    const g=e[2]*(e[0]===W[i-1]?1:-1);
    if(Math.abs(g)===1)x+=Math.sign(g);
    if(Math.abs(g)===2)y+=Math.sign(g);
   }
   const q=[W[i],x,y],j=i===0?u:i===D?v:null;
   if(j!==null&&endpoints.has(j)){assert.deepEqual(endpoints.get(j),q);continue;}
   if(j!==null)endpoints.set(j,q);
   assert(!seen.has(key(q)));seen.add(key(q));S.push(q);
  }
 }
 for(let i=0;i<4;i++){
   path(top,i,i+1,i*d[0],i*d[1]);
   path(bottom,5+i,6+i,i*d[0]+w[0],i*d[1]+w[1]);
 }
 for(let i=0;i<5;i++)path(rung,i,5+i,i*d[0],i*d[1]);
 assert.equal(endpoints.size,10);assert.equal(S.length,13*D-3);
 const bad=new Set();let pairs=0, maxGcd=0;
 for(let j=0;j<S.length;j++)for(let i=0;i<j;i++)if(S[i][0]===S[j][0]){
   let g=gcd(Math.abs(S[i][1]-S[j][1]),Math.abs(S[i][2]-S[j][2]));assert(g>0);pairs++;maxGcd=Math.max(maxGcd,g);
   for(let p=2;p<=g;p++)if(g%p===0){bad.add(p);while(g%p===0)g/=p;}
 }
 assert([...bad].every(p=>p<=7));assert.equal(maxGcd,{theta:8,b1:10,b2:8}[name]);
 console.log(JSON.stringify({name,scale:D,vertices:S.length,pairs,maxGcd,excludedPrimes:[...bad].sort((a,b)=>a-b)}));
}
