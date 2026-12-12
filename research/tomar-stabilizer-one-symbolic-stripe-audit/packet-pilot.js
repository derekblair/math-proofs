'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
const {directTrivialCharts,chartSetup}=require('../project');
const {stripeInventory,profile,chartKey}=require('./stripes');
const old=Object.fromEntries([0,1,2,3].flatMap(i=>fs.readFileSync(`RUN${i}.log`,'utf8').trim().split('\n').map(JSON.parse)).map(x=>[x.id,x]));
const n=Number(process.argv[2]||32);
const input=fs.readFileSync('MANIFEST.log','utf8').trim().split('\n').map(JSON.parse);
const targets=input.filter(s=>s.i%(4096/n)===4096/(2*n));
const cache=new Map(),seen=new Set(),all=[],residual=[];let charts=0,open=0,firstOnly=0, tested=0,reused=0;
for(const rec of targets){
 const K=rec.packet.join(',');
 if(seen.has(K))continue;
 seen.add(K);
 const T=stripeInventory(rec.packet,cache);
 if(T.charts!==rec.length||directTrivialCharts(rec.packet).length!==T.charts)throw Error('bad chart scope');
 for(const q of [[0,0,0],T.axes.map(a=>a-1)]){
  const expected=chartSetup(rec.packet,-1,chartKey(T.X,q)).states;
  for(let o=0;o<3;o++){
   const actual=profile(T.X,q,o);
   if(actual.some((r,j)=>r.L.length&&JSON.stringify(r)!==JSON.stringify({p:expected[j].p,q:expected[j].q,L:expected[j].L})))
    throw Error('direct profile is not the exact legacy chart projection');
  }
 }

 const ords=directTrivialCharts(rec.packet), base=rec.rank-ords.indexOf(rec.ordinal);
 const [u,v,w]=T.order,ij=[0,0,0];
 const hit=new Set();
 // Deliberate sampled control expands residual stripes, not required in
 // future production certification of the excluded rank blocks.
 for(const S of T.stripes){
  ij[v]=S.j;ij[w]=S.k;
  for(let i=0;i<T.axes[u];i++)if(S.allowed&(1n<<BigInt(i))){
   ij[u]=i;hit.add(chartKey(T.X,ij));
  }
 }
 if(hit.size!==T.open||[...hit].some(x=>!directTrivialCharts(rec.packet).includes(x)))throw Error('rank map mismatch');
 for(const [k,ordinal] of ords.entries()){
  const id=crypto.createHash('sha256').update(`tomar-trivial-v1:${K}:${ordinal}\n`,'ascii').digest('hex');
  const row={i:base+k,rank:base+k,packet:rec.packet,length:rec.length,ordinal,id};
  all.push(row);if(hit.has(ordinal))residual.push(row);
 }

 for(const example of input)if(example.packet.join(',')===K&&old[example.id].ext>0&&!hit.has(example.ordinal))
  throw Error('unsound partial elimination');
 charts+=T.charts;open+=T.open;firstOnly+=T.firstOnly;tested+=T.stats.tested;reused+=T.stats.reused;
 console.log(JSON.stringify({packet:rec.packet,chartSampleRank:rec.rank,charts:T.charts,open:T.open,axes:T.axes,stats:T.stats}));
}
console.log(JSON.stringify({sampledPackets:seen.size,charts,open,firstOnly,tested,reused,cpu:process.cpuUsage()}));

if(process.env.EMIT_COMPARISON){
 for(const [f,R] of [['all',all],['residual',residual]]){
  const out=R.sort((a,b)=>a.i-b.i);
  if(new Set(out.map(x=>x.i)).size!==out.length)throw Error('overlapping comparison packet scopes');
  fs.writeFileSync(`symbolic-size1/${f}.manifest`,out.map(x=>JSON.stringify(x)).join('\n')+'\n');
 }
}
