
"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const witnesses=JSON.parse(fs.readFileSync(process.argv[2]??"witnesses.json","utf8"));

const E={
 ladder:[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],
 barbell1:[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],
 barbell2:[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]]
};
const gcd=(x,y)=>y?gcd(y,x%y):Math.abs(x), mod=(x,p)=>(x%p+p)%p;
const mul=([x,y,z],[a,b,c])=>[x+a,y+b,z+c+y*a],inv=([x,y,z])=>[-x,-y,-z+x*y],bin=k=>k*(k-1)/2;
const P=[7,11,13];
for(const {name,m,W} of witnesses){
 const G=[];let g=[0,0,0];
 for(let i=0;i<W.length;i++){G.push(g);const a=W[i],b=W[(i+1)%W.length];const e=E[name].find(([c,d])=>a===c&&b===d||a===d&&b===c);if(!e)throw Error(name+" adjacency");const s=e[0]===a?1:-1;g=mul(g,e[2]===1?[s,0,0]:e[2]===2?[0,s,0]:[0,0,0]);}
 if(g.some(x=>x!==0))throw Error(name+" closure");
 const dirs=new Map(),full=new Map();let n=0,Z=0;
 for(let i=0;i<W.length;i++)for(let j=i+1;j<W.length;j++)if(W[i]===W[j]){
   n++;const [x,y,z]=mul(G[i],inv(G[j]));if(!x&&!y){if(!z||Math.abs(z)>5)throw Error("central");Z++;continue;}
   assert(Math.abs(x)<=5 && Math.abs(y)<=5);let k=gcd(x,y);if(x<0||x===0&&y<0)k=-k;const a=x/k,b=y/k;
   const t=z-a*b*bin(k),f=gcd(t,k);const den=Math.abs(k)/f,num=t*Math.sign(k)/f;
   const key=a+","+b; const prev=full.get(key)??[];prev.push([k,t]);full.set(key,prev);if(!dirs.has(key))dirs.set(key,new Set());dirs.get(key).add(num+"/"+den);
 }
 const invm=(a,p)=>Array.from({length:p-1},(_,i)=>i+1).find(b=>mod(a*b,p)===1);
 const maxmod=p=>{const map=new Map();for(const [d,Y] of dirs){const [a,b]=d.split(",").map(Number);const slope=mod(a,p)===0?"∞":mod(b*invm(a,p),p);
    const s=map.get(slope)??{sum:0,raw:[]};s.sum+=new Set([...Y].map(q=>{const [x,y]=q.split("/").map(Number);return mod(x*invm(y,p),p)})).size;s.raw.push(d);map.set(slope,s);}
    return [...map.values()].sort((x,y)=>y.sum-x.sum)[0];};
 
 const expected={ladder:{n:328,Z:8,G:9,D:13,fail:"∞"},barbell1:{n:272,Z:5,G:7,D:9,fail:"0"},barbell2:{n:224,Z:9,G:7,D:5,fail:"0"}}[name];
 assert.equal(n,expected.n);assert.equal(Z,expected.Z);
 const maxRational=Math.max(...[...dirs.values()].map(s=>s.size));
 const directions=[...dirs.keys()].map(d=>d.split(",").map(Number));
 let maxDet=0; for(let i=0;i<directions.length;i++)for(let j=i+1;j<directions.length;j++){
  const [a,b]=directions[i],[c,d]=directions[j];maxDet=Math.max(maxDet,Math.abs(a*d-b*c));
 }
 assert.equal(maxRational,expected.G);assert.equal(maxDet,expected.D);assert(maxDet<17);
 assert(maxmod(11).sum<11&&maxmod(13).sum<13); for(const p of [11,13]){const M=new Map();for(const[d,Y] of dirs){const[a,b]=d.split(",").map(Number);const s=mod(a,p)===0?"∞":String(mod(b*invm(a,p),p));M.set(s,(M.get(s)??0)+Y.size);}assert(Math.max(...M.values())<=9); }
 const bad=(p,useResidues=true)=>{
  const map=new Map();for(const [d,Y] of dirs){const[a,b]=d.split(",").map(Number);const s=mod(a,p)===0?"∞":String(mod(b*invm(a,p),p));const hits=useResidues?new Set([...Y].map(q=>{const[x,y]=q.split("/").map(Number);return mod(x*invm(y,p),p);})).size:Y.size;map.set(s,(map.get(s)??0)+hits);}
  return [...map].filter(([,n])=>n>=p).map(([d])=>d).sort();
 };
 assert.deepEqual(bad(7),[expected.fail]);
 const mp7=new Map();for(const[d,Y] of dirs){const[a,b]=d.split(",").map(Number);const s=mod(a,7)===0?"∞":String(mod(b*invm(a,7),7));mp7.set(s,(mp7.get(s)??0)+Y.size);}
 const largest7Power=Math.max(...mp7.values());assert(largest7Power<49);

 const slopes=(n,a,b)=>mod(a,3)!==0?"a"+mod(b*invm(a,n),n):"b"+mod(a*invm(b,n),n);
 const bound=p=>{
  const once=new Map();let mult=0;
  for(const[d,L]of full){
   const[a,b]=d.split(",").map(Number),sl=mod(a,p)?String(mod(b*invm(a,p),p)):"∞";
   const U=new Set(),V=new Set();
   for(const[k,t]of L){const f=gcd(k,t),q=(t*Math.sign(k)/f)+"/"+(Math.abs(k)/f);(mod(k,p)===0?V:U).add(q);}
   once.set(sl,(once.get(sl)??0)+U.size);mult+=p*V.size;
  }
  return mult+Math.max(...once.values());
 };
 const b3=bound(3),b5=bound(5);assert(b3<27&&b5<25);
 const unit9=new Map(),nonunit=new Map(),axisOffsets=new Map();
 for(const[d,L]of full){
  const[a,b]=d.split(",").map(Number),sl=slopes(9,a,b),mod3=slopes(3,a,b);
  const unit=new Set(L.filter(([k])=>mod(k,3)!==0).map(([k,t])=>mod(t*invm(k,9),9)));
  if(unit.size)unit9.set(sl,(unit9.get(sl)??0)+unit.size);
  if(d==="1,0"||d==="0,1")axisOffsets.set(sl,unit);
  const non=new Set(L.filter(([k])=>mod(k,3)===0).map(([k,t])=>{assert.equal(Math.abs(k),3);return mod(Math.sign(k)*t,9);}));
  if(non.size){assert.equal(non.size,new Set([...non].map(t=>mod(t,3))).size);assert(!nonunit.has(mod3));nonunit.set(mod3,non);}
 }
 assert(nonunit.size<=3);
 const ls=[...Array.from({length:9},(_,i)=>"a"+i),"b0","b3","b6"];
 const conflicts=ls.filter(d=>{
   const sl=d[0]==="b"?"b0":"a"+(+d.slice(1)%3);
   return (unit9.get(d)??0)+3*(nonunit.has(sl)?1:0)>=9;
 });
 assert.deepEqual(conflicts,name==="ladder"?["a0","b0"]:[]);
 for(const d of conflicts){const offsets=axisOffsets.get(d);assert.equal(offsets.size,unit9.get(d));
   const allowed=[...Array(9).keys()].filter(t=>!offsets.has(t));
   assert(new Set(allowed.map(t=>mod(t,3))).size>=2);
 }
 // Independent literal Schreier replay: the model consists of left cosets
 // of a cyclic noncentral subgroup of the finite upper Heisenberg group.
 let modelCount=0;
 for(const p of P)for(const slope of [...Array(p).keys(),"∞"]){
  const [a,b]=slope==="∞"?[0,1]:[1,slope];
  const Pmul=([x,y,z],[u,v,w])=>[mod(x+u,p),mod(y+v,p),mod(z+w+x*v,p)];
  const u=[1,0,0],v=[0,1,0],H=[[0,0,0]];
  for(let k=1;k<p;k++)H.push(Pmul(H[k-1],[a,b,0]));
  const key=x=>x.join(",");
  const canon=g=>H.map(h=>key(Pmul(h,g))).sort()[0];
  const visited=new Set();let found=false;
  for(const switchLabels of [false,true]){
   for(let x=0;x<p&&!found;x++)for(let y=0;y<p&&!found;y++)for(let z=0;z<p&&!found;z++){
    let g=[x,y,z];const start=canon(g),record=switchLabels+start;if(visited.has(record))continue;visited.add(record);
    let good=true;const mark=new Set();
    for(let i=0;i<W.length;i++){
     const at=[W[i],canon(g)].join("/");if(mark.has(at)){good=false;break;}mark.add(at);
     const s=W[i],t=W[(i+1)%W.length];const e=E[name].find(([j,k])=>(j===s&&k===t)||(j===t&&k===s));
     const gain=e[2],sign=(e[0]===s?1:-1)*(switchLabels&&name==="ladder"?-1:1), use=switchLabels&&gain!==0?3-gain:gain;
     if(use)g=Pmul(g,use===1?[sign,0,0]:[0,sign,0]);
    }
    if(good){assert.equal(canon(g),start);found=true;}
   }
  }
  assert(found,name+", "+p+", "+slope);modelCount++;
 }
 console.log(JSON.stringify({name,n,Z,maxRational,maxDet,p7Bad:bad(7),maxP7Power:largest7Power,max11:maxmod(11).sum,max13:maxmod(13).sum,b3,b5,nonunit9Slopes:nonunit.size,axis9Exceptions:conflicts,modelCount}));
}
