const assert=require('node:assert/strict'),fs=require('node:fs');
const L=fs.readFileSync(process.argv[2]||'CENSUS.log','utf8').trim().split('\n');
const data=JSON.parse(L.at(-1));
const E=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]], shape=[];
const shapeLine=L.find(x=>x.startsWith('canonical status words '));
for(const s of JSON.parse(shapeLine.slice(shapeLine.indexOf('[')))){
  const parts=s?s.split(',').map(q=>q.split(':').map(Number)):[];
  shape.push([parts.reduce((m,x)=>m+x[0],0),parts.reduce((m,x)=>m+x[1],0)]);
}
let dead=[],live=[];
for(const [k,rows] of Object.entries(data)){
 const e=[...k].map(Number),iH=[0,0,0,0];
 let x=0,l=0;
 for(let j=0;j<6;j++){if(e[j]===3){x++;for(const v of E[j])iH[v]++;}if(e[j]===1)l++;}
 const opts=E.map(([a,b],j)=>e[j]?[[0,0]]:j===5?shape:Array.from({length:4},(_,p)=>[p,0]));
 let pass=0;
 for(const a of rows[0])for(const b of rows[1])for(const c of rows[2])for(const f of rows[3]){
 const H=[a,b,c,f].map((z,i)=>z-iH[i]);if(Math.min(...H)<0)continue;
 function pick(j,h,d,P){
  if(j===E.length){const Q=h.reduce((u,v)=>u+v,0);if(Q%2||Q/2>x+d-l||4+P+Q>29)return;pass++;return;}
  const [u,v]=E[j];
  for(const [p,e] of opts[j])if(p<=h[u]&&p<=h[v]){
    const w=h.slice();w[u]-=p;w[v]-=p;pick(j+1,w,d+e,P+p);
  }
 }
 pick(0,H,0,0);
 }
 (pass?live:dead).push([k,pass]);
}
console.log(JSON.stringify({chartOK:Object.keys(data).length,incidenceDead:dead.length,incidenceLive:live.length,independentCase:live.find(x=>x[0]==='000000'),dead:dead.map(x=>x[0])}));
