"use strict";
const pred=[0,0,1,3,5,15,31,63,255,95,767,1023,4095,1791], n=pred.length;
const related=(u,v)=>!!(pred[v]>>u&1);
for(let v=0;v<n;v++)for(let u=0;u<n;u++)if(related(u,v)&&(u>=v||(pred[u]&pred[v])!==pred[u]))throw Error("not transitively closed");
const chains=[[0,2,4,6,9,10,13],[1,3,5,7,8,11,12]];
if(new Set(chains.flat()).size!==n||chains.some(x=>x.some((v,i)=>i&& !related(x[i-1],v)))||related(0,1)||related(1,0))throw Error("width two");
const rankWords=[],seen=new Set();
function visit(xs,used){
 if(xs.length===n){const rank=[];xs.forEach((v,i)=>rank[v]=i);const key=xs.join(",");
  if(seen.has(key))throw Error("duplicate");seen.add(key);rankWords.push(rank);return;}
 for(let v=0;v<n;v++)if(!(used>>v&1)&&(pred[v]&used)===pred[v])visit([...xs,v],used|1<<v);
}
visit([],0);
const N=rankWords.length,events=[];
const mass=(u,v)=>rankWords.reduce((t,w)=>t+(w[u]<w[v]),0);
for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(!related(u,v)&&!related(v,u)){
 const f=mass(u,v), b=mass(v,u);if(f+b!==N||f===b)throw Error("partition/tie");
 const [i,j]=f<b?[u,v]:[v,u];events.push({first:i,second:j,p:Math.min(f,b)});
}
const q=Math.max(...events.map(e=>e.p)), top=events.filter(e=>e.p===q);
const outside=(a,b)=>rankWords.reduce((t,w)=>t+(w[a.first]<w[a.second]&&w[b.first]>w[b.second]),0);
const bests=top.map(b=>Math.max(...events.map(a=>outside(a,b))));
const gold=[];
for(const b of events)for(const a of events)if(a.p<=b.p&&2*b.p+outside(a,b)>=N)gold.push({
 first:[b.first,b.second,b.p],second:[a.first,a.second,a.p],outside:outside(a,b)});
if(N!==806||events.length!==16||q!==288||top.map(e=>[e.first,e.second].join(",")).join(";")!=="6,5;9,7"||
   bests.join(",")!=="196,196"||gold.length!==2||!gold.some(a=>String(a.first)==="1,0,281"&&String(a.second)==="2,1,244"&&a.outside===244))throw Error("counterexample totals");
console.log(JSON.stringify({N,events,top,bests,gold},null,2));