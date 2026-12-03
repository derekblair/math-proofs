"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const packet=JSON.parse(fs.readFileSync(process.argv[2]??"charts.json","utf8"));
const E=[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]],S=[[0,1],[0,2],[1,2],[0,3],[1,3],[2,3]];
const mod=(x,p)=>(x%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),key=a=>a.join(",");
const roster=new Set(),caseInfo=[];
for(const {kind,p,case:c,D,paths}of packet){
 const id=[kind,p,c].join();assert(!roster.has(id));roster.add(id);
 assert([8,16,32].includes(D));assert.equal(paths.length,6);const ends=new Map(),sites=new Set();
 const non=kind==="heisenberg"||kind==="strong25",X=kind==="strong25"||kind==="abelian25"?25:p;
 const convert=([i,x,y,z])=>non?[i,x,y,mod(x*y-z,5)]:[i,x,y];
 function step(a,b,m){
  const [u,x,y,z]=a,s=m===0?0:(m>0?1:-1),k=Math.abs(m);
  if(non){
    if(k===1)return [b,mod(x+s,X),y,z];
    if(k===2){const carry=Math.floor((y+s)/5);return [b,x,mod(y+s,5),mod(z+s*x-carry*c,5)];}
    return [b,x,y,z];
  }
  const dx=k===1?s:k===2&&kind==="abelian25"?s*c:0,dy=k===2?s:0;
  return kind==="integer"?[b,x+dx,y+dy]:[b,mod(x+dx,X),mod(y+dy,p)];
 }
 for(let j=0;j<6;j++){
   const [a,b]=S[j],W=paths[j].map(convert);assert.equal(W.length,D+1);
   for(const [u,v]of [[a,W[0]],[b,W.at(-1)]]){if(ends.has(u)){assert.equal(key(ends.get(u)),key(v));continue;}ends.set(u,v);assert(!sites.has(key(v)));sites.add(key(v));}
   for(let i=1;i<W.length;i++){
    const f=E.find(([u,v])=>(u===W[i-1][0]&&v===W[i][0])||(v===W[i-1][0]&&u===W[i][0]));assert(f);
    assert.equal(key(step(W[i-1],W[i][0],f[2]*(f[0]===W[i-1][0]?1:-1))),key(W[i]));
    if(i+1<W.length){assert(!sites.has(key(W[i])));sites.add(key(W[i]));}
   }
 }
 assert.equal(sites.size,6*D-2);
 let exceptional=[];
 if(kind==="integer"){
   const V=[...sites].map(s=>s.split(",").map(Number)),bad=new Set();
   for(let i=0;i<V.length;i++)for(let j=0;j<i;j++)if(V[i][0]===V[j][0]){
    let d=gcd(V[i][1]-V[j][1],V[i][2]-V[j][2]);assert(d>0&&d<=11);
    for(let k=2;k<=d;k++)if(d%k===0){bad.add(k);while(d%k===0)d/=k;}
   }
   exceptional=[...bad].sort((a,b)=>a-b);assert.deepEqual(exceptional,[2,3,5,7,11]);
 }
 caseInfo.push({kind,p,c,D,phases:sites.size,...(exceptional.length?{exceptional}:{})});
}
const expected=["integer,0,0","elementary,7,0","elementary,11,0","heisenberg,5,0",...Array.from({length:4},(_,i)=>"abelian25,5,"+(i+1)),...Array.from({length:5},(_,i)=>"strong25,5,"+i)];
assert.deepEqual([...roster].sort(),expected.sort());console.log(JSON.stringify({charts:caseInfo,phases:caseInfo.reduce((a,x)=>a+x.phases,0)}));
