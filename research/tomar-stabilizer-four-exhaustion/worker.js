'use strict';
// One immutable, independently replayable receipt per exact rank interval.
// Run only explicitly; this file does not schedule any work.
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),{spawnSync}=require('node:child_process');
process.chdir(__dirname);
const [lo,hi]=process.argv.slice(2,4).map(Number);
const output=process.argv[4];
if(!output||!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<0||hi>12435||lo>=hi||hi-lo>16384)
 throw Error('usage: node worker.js LO HI RECEIPT_DIRECTORY, with 0 < HI-LO <= 16384');
fs.mkdirSync(output,{recursive:true});
const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
const source=['worker.js','run-s4.js','manifest-s4.js','generic-chart.js','project.js','affine.js','grid-order.js'].map(p=>[p,sha(fs.readFileSync(p))]);
const master=sha(fs.readFileSync('S4-MASTER.log'));
if(master!=='935df18c4f0aae131d9a5cf98191098827ec103648a0bb00ccf7931712b6a982')throw Error('bad master fingerprint');
const env={...process.env,TOMAR_FAST_GRIDS:'1',TOMAR_FAST_LITERAL:'1'};
const key={scope:'tomar-s4-v1',lo,hi,master,source};
const stem=path.join(output,`s4-${lo}-${hi}`);
const done=stem+'.done.json';
function valid(d){
 return JSON.stringify(d.key)===JSON.stringify(key)&&d.summary.charts===hi-lo &&
  d.summary.charts===d.summary.pre+d.summary.empty+d.summary.nonempty &&
  d.summary.exteriors===d.summary.cover+d.summary.inside+d.summary.support+d.summary.survivors &&
  /^[a-f0-9]{64}$/.test(d.stdoutSHA256)&&/^[a-f0-9]{64}$/.test(d.manifestSHA256);
}
if(fs.existsSync(done)){
 const d=JSON.parse(fs.readFileSync(done,'utf8'));
 if(!valid(d))throw Error('conflicting completed receipt; choose a new directory for changed code');
 console.log(JSON.stringify({alreadyDone:done,stdoutSHA256:d.stdoutSHA256}));
 process.exit(0);
}
const attempt=`${Date.now()}-${process.pid}-${crypto.randomBytes(4).toString('hex')}`;
function commit(file,record){
 // The directory and all paths are local. Hard-link exclusively to avoid
 // clobbering a concurrent completed receipt.
 const tmp=file+'.'+attempt+'.tmp';
 const fd=fs.openSync(tmp,'wx');
 try{fs.writeFileSync(fd,JSON.stringify(record)+'\n');fs.fsyncSync(fd);}
 finally{fs.closeSync(fd);}
 try{fs.linkSync(tmp,file);}finally{fs.unlinkSync(tmp);}
 const parent=fs.openSync(path.dirname(file),'r');
 try{fs.fsyncSync(parent);}finally{fs.closeSync(parent);}
}
const start=stem+'.'+attempt+'.start.json';
commit(start,{key,attempt,start:new Date().toISOString()});
const mf=stem+'.'+attempt+'.manifest.tmp';
function exec(prog,args,settings=env){
 const q=spawnSync(process.execPath,[prog,...args],{env:settings,maxBuffer:32<<20});
 if(q.error||q.status!==0)throw Error(`child ${prog} failed: ${q.error||q.signal||q.status}; ${q.stderr}`);
 return q;
}
function rows(buf){
 if(!buf.length||buf.at(-1)!==10)throw Error('line-truncated child output');
 return String(buf).trimEnd().split('\n').map(JSON.parse);
}
try{
 const m=exec('manifest-s4.js',[String(lo),String(hi)]);
 fs.writeFileSync(mf,m.stdout,{flag:'wx'});
 const r=exec('run-s4.js',[],{...env,TOMAR_MANIFEST:mf});
 const V=rows(m.stdout), R=rows(r.stdout);
 if(V.length!==hi-lo||R.length!==V.length)throw Error('wrong output extent');
 const summary={charts:R.length,pre:0,empty:0,nonempty:0,exteriors:0,support:0,inside:0,cover:0,survivors:0,lines:0};
 const hard=[];
 for(let j=0;j<R.length;j++){
  const a=V[j],b=R[j];
  if(a.i!==lo+j||a.rank!==a.i||b.i!==a.i||a.id!==b.id)throw Error('wrong exact ID or order');
  summary.lines+=b.lines;
  if(b.pre){if(b.pre.missing<=0)throw Error('unproven projected rejection');summary.pre++;continue;}
  if(b.signs.reduce((x,y)=>x+y,0)!==b.ext)throw Error('sign conservation');
  summary[b.ext?'nonempty':'empty']++;
  let losses=0;
  for(const [k,n] of Object.entries(b.losses)){
   const gate=k.split(':')[1];
   if(!['cover','inside','support'].includes(gate)||!Number.isSafeInteger(n)||n<=0)throw Error('invalid losses');
   summary[gate]+=n;losses+=n;
  }
  if(losses+b.survives.length!==b.ext)throw Error('cover conservation');
  summary.exteriors+=b.ext;summary.survivors+=b.survives.length;
  if(b.survives.length)hard.push({chart:a,candidates:b.survives});
 }
 const receipt={key,attempt,start,finish:new Date().toISOString(),manifestSHA256:sha(m.stdout),stdoutSHA256:sha(r.stdout),summary,hard,resources:JSON.parse(String(r.stderr)).usage};
 if(!valid(receipt))throw Error('invalid receipt');
 commit(done,receipt);
 console.log(JSON.stringify({done,summary,stdoutSHA256:receipt.stdoutSHA256}));
}finally{if(fs.existsSync(mf))fs.unlinkSync(mf);}
