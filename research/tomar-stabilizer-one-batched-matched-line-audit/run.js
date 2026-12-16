'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
const P=require('./project'),A=require('./affine');
const m=Number(process.argv[2]||0), k=Number(process.argv[3]||1);
if(!Number.isInteger(m)||!Number.isInteger(k)||m<0||m>=k)throw Error('invalid shard');
const manifest=fs.readFileSync(process.env.TOMAR_MANIFEST||'MANIFEST.log','utf8').trim().split('\n').map(JSON.parse);
if(new Set(manifest.map(s=>s.id)).size!==manifest.length)throw Error('duplicate chart IDs');
const Bat=process.env.TOMAR_BATCHED_LINE?require("./batch"):null;
const PG=A.setup(0), C=A.independentGeo(PG,0,1);
if(C.rows!==1296||A.directGate(PG,0,1,true).absent||A.independentlyAdmitsPair(PG,0,1,C)!==3)
 throw Error('PG positive fixture');
let sum={charts:0,pre:0,empty:0,exteriors:0,support:0,inside:0,cover:0,survivors:0,lines:0};
for(const r of manifest.filter(x=>x.i%k===m)){
 const {id,packet,ordinal}=r;
 if(crypto.createHash('sha256').update(`tomar-trivial-v1:${packet.join(',')}:${ordinal}\n`,'ascii').digest('hex')!==id)throw Error('chart ID mismatch');
 sum.charts++;
 const M=P.chartSetup(packet,-1,ordinal);
 let pre=null, lines=0;
 for(const [p,q] of P.dirs){
  lines++;
  const G=P.projectedRows(M,p,q,true), missing=G.support.filter(x=>!x).length;
  if(!missing)continue;
  if(P.rowSignature(G.rows)!==P.rowSignature(P.byZeroRows(M,p,q)))throw Error('independent projected row sets disagree');
  pre={p,q,missing};break;
 }
 sum.lines+=lines;
 if(pre){sum.pre++;console.log(JSON.stringify({i:r.i,id,pre,lines}));continue;}
 const losses={}, survives=[];
 let ext=0;
 let pending=[], plan=null;
 const consume=(G,sign,bat=null)=>{
  ext++;
  for(const [p,q] of P.dirs){
   const use=bat&&p===0&&q===1;
   const direct=use?null:A.directGate(G,p,q,true), D=A.independentGeo(G,p,q);
   let absent;
   if(use){
    const ref=Bat.directIDs(G,p,q,{support:D.extSupport},plan.ID);
    const chk=bat.gate.support.map(x=>!!(x&bat.bit));
    if(chk.some((x,i)=>x!==!!ref[i]))throw Error('batch exterior support differs from independent geometry');
    absent=chk.filter(x=>!x).length;
    if((!absent)!==!!(bat.gate.pass&bat.bit))throw Error('batch pass tally inconsistent');
   }else{
    absent=direct.absent;
    if(D.extSupport.some((x,i)=>x!==direct.support[i]))throw Error('independent exterior mismatch');
   }
   let why;
   if(absent)why='support';
   else{
    const B=A.lifted(G,p,q,false);
    if(D.rows!==B.fullRows||D.usedInside.some((S,j)=>S.size!==B.usedInside[j].size||[...S].some(x=>!B.usedInside[j].has(x))))
     throw Error('independent inside mismatch');
    if(use){
     const decoded=Bat.insideSupportsFromLiteral(G,p,q,D.usedInside);
     for(let l=0;l<2;l++)for(let j=0;j<81;j++)
      if(!!decoded[l][j]!==!!(bat.inside[l][j]&bat.bit))throw Error('batch inside support differs from independent geometry');
     if(!!(bat.viable.pass&bat.bit)!==B.viable.every(x=>x>0))throw Error('batch interior viability differs');
    }
    if(B.viable.some(x=>!x))why='inside';
    else {
     const E=A.lifted(G,p,q,true);
     const admit=E.source.some(A.exactRows), fresh=A.independentlyAdmitsPair(G,p,q,D)>0;
     if(admit!==fresh)throw Error('independent exact cover mismatch');
     if(!admit)why='cover';
    }
   }
   if(why){sum[why]++;const key=p+','+q+':'+why;losses[key]=(losses[key]??0)+1;return;}
  }
  sum.survivors++;survives.push({sign,labels:G.labels,exterior:G.exterior});
 };
 function drain(){
  if(pending.length<32){for(const [G,sign] of pending)consume(G,sign);}
  else{
   plan??=Bat.planRows(pending[0][0],0,1);
   const vals=pending.map(([G])=>Uint8Array.from(G.exterior.slice(30).flatMap(L=>L.slice(1,3).map(v=>(v-9)%3))));
   if(vals.some(v=>v.length!==108||v.some(x=>x>2)))throw Error('bad batch occurrence vector');
   const gate=Bat.batchGate(plan,vals,true), inside=Bat.innerBatch(plan,gate), viable=Bat.viability(inside,gate.pass);
   for(const [i,[G,sign]] of pending.entries())consume(G,sign,{bit:1n<<BigInt(i),gate,inside,viable});
  }
  pending=[];
 }
 const signs=A.chartVisit(packet,ordinal,(G,sign)=>{
  if(!Bat){consume(G,sign);return;}
  pending.push([G,sign]);if(pending.length===128)drain();
 });
 if(Bat)drain();
 if(ext!==signs.reduce((x,y)=>x+y,0))throw Error('affine count mismatch');
 if(!ext)sum.empty++;
 sum.exteriors+=ext;
 console.log(JSON.stringify({i:r.i,id,lines,signs,ext,losses,survives}));
}
console.error(JSON.stringify({m,k,sum,usage:process.resourceUsage()}));
