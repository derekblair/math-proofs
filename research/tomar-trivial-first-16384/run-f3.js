'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
const P=require('./project'),A=require('./affine-f3');
const m=Number(process.argv[2]||0), k=Number(process.argv[3]||1);
if(!Number.isInteger(m)||!Number.isInteger(k)||m<0||m>=k)throw Error('invalid shard');
const manifest=fs.readFileSync(process.env.TOMAR_MANIFEST||'MANIFEST.log','utf8').trim().split('\n').map(JSON.parse);
if(new Set(manifest.map(s=>s.id)).size!==manifest.length)throw Error('duplicate chart IDs');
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
 const signs=A.chartVisit(packet,ordinal,(G,sign)=>{
  ext++;
  for(const [p,q] of P.dirs){
   const guard=A.directGate(G,p,q,true), D=A.independentGeo(G,p,q);
   if(D.extSupport.some((x,i)=>x!==guard.support[i]))throw Error('independent exterior mismatch');
   let why;
   if(guard.absent)why='support';
   else{
    const B=A.lifted(G,p,q,false);
    if(D.rows!==B.fullRows||D.usedInside.some((S,j)=>S.size!==B.usedInside[j].size||[...S].some(x=>!B.usedInside[j].has(x))))
     throw Error('independent inside mismatch');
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
 });
 if(ext!==signs.reduce((x,y)=>x+y,0))throw Error('affine count mismatch');
 if(!ext)sum.empty++;
 sum.exteriors+=ext;
 console.log(JSON.stringify({i:r.i,id,lines,signs,ext,losses,survives}));
}
console.error(JSON.stringify({m,k,sum,usage:process.resourceUsage()}));
