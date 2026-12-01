"use strict";
const {execFileSync}=require("node:child_process");
const {createHash}=require("node:crypto");
const archive=process.env.SOLE16_ARCHIVE;
if(!archive)throw Error("Set SOLE16_ARCHIVE to the unpacked .tar.gz archive file");
const source=name=>execFileSync("tar",["xOf",archive,name],{encoding:"utf8"});
if(createHash("sha256").update(require("node:fs").readFileSync(archive)).digest("hex")!=="d5010ba273b07d9e026fd9d8d8cc88e7ebc47379539bb107765996aa6ac2c207")throw Error("capsule hash");
const pins=new Map(source("SOURCE.sha256").trimEnd().split("\n").map(l=>{const [hash,name]=l.split(/\s+/);return [name,hash];}));
for(const name of ["leaf-refined.js","sole.js","group-scout-refined.js","group-7.js","neg-refine.js","model-control.js","neg-control.py"]){
 if(createHash("sha256").update(source(name)).digest("hex")!==pins.get(name))throw Error("capsule pin "+name);
}
const requireMap=new Map();
function local(name){
 if(!name.startsWith("./"))return require(name);
 if(requireMap.has(name))return requireMap.get(name);
 const m={exports:{}};
 Function("require","module","exports",source(name.slice(2)))(local,m,m.exports);
 requireMap.set(name,m.exports);return m.exports;
}
const pin="26f12258e0c6c9f67828cc6353a55bdb90c1adadad1933466a87834c7657417e";
const original=source("leaf-refined.js");
if(createHash("sha256").update(original).digest("hex")!==pin)throw Error("predecessor pin");
const pre=original.split(/^let raw=/m)[0];
const grouped=source("sole.js").split("const memoG=new Map();")[1].split("const J=[[1,0]],counts=")[0];
const work=String.raw`
const assert=require("node:assert/strict");
const H=require("node:crypto");
const G=require("./group-scout-refined.js"), G7=require("./group-7.js");
const leaf={b:1,l:1,d:0,pos:[]};
const pack=({b,l,d,pos})=>[b,l,d,pos.map(pack)];
const memoG=new Map();`+grouped+String.raw`
const digest=H.createHash("sha256"), openDigest=H.createHash("sha256");
let raw=0n,center=0n,residual=0n,gTotal=0n,profiles=0,checks=0, open=0, openW=0n;
const count={},groupCount={},relevant=[];
const min=Number(process.env.BEGIN||0), stride=Number(process.env.STRIDE||1), max=Number(process.env.MAXH??7);
const canonRows=[];
function canon(p){return JSON.stringify([p[0],p[1],p[2],p[3].map(canon).sort().map(JSON.parse)]);}
let idx=-1;
for(const a of Ct[7])for(const b of Ct[9]){
 const J=[[1,0],[a.b,2*a.s],[b.b,2*b.s]];
 raw+=a.w*b.w;
 if(queue(J,17)){center+=a.w*b.w;continue;}
 const p7=noArm(a,1,[J[0],J[2]]),p9=noArm(b,1,J.slice(0,2)); if(!p7||!p9)continue;
 residual+=p7*p9;
 if(++idx%stride!==min)continue;
 const L=grouped(a,1,[J[0],J[2]]), R=grouped(b,1,J.slice(0,2));
 relevant.push([a.id,b.id,L.length,R.length,String(p7*p9)]);
 const r0=gTotal;
 for(const l of L)for(const r of R){
  profiles++;const w=l.weight*r.weight;gTotal+=w;
  const k=[pack(l.node),pack(r.node)];
  digest.update(JSON.stringify([k,String(w)])+"\n");
  canonRows.push(JSON.stringify([JSON.parse(canon(k[0])),JSON.parse(canon(k[1])),String(w)]));
  let z=null;
  for(let h=3;h<=Math.min(max,6)&&!z;h++)z=G.run([leaf,l.node,r.node],h);
  if(!z&&max===7)z=G7.run([leaf,l.node,r.node],7);
  const y=z?.h||0;
  count[y]=(count[y]||0n)+w;
  groupCount[y]=(groupCount[y]||0)+1;
  if(z)checks+=z.models;
  else {
   open++;openW+=w;
   const row=JSON.stringify({p:k,w:String(w)});
   openDigest.update(row+"\n");
   if(process.env.EXPORT==="1")console.log(row);
  }
  if(profiles%25000===0)console.error(JSON.stringify({phase:"progress",profiles,open,checks}));
 }
 assert.equal(gTotal-r0,p7*p9);
}
assert.equal(residual,17820404n);
if(stride===1)assert.equal(residual,gTotal);
const sorted=H.createHash("sha256");for(const r of canonRows.sort())sorted.update(r+"\n");
const canonicalHash=sorted.digest("hex");
if(stride===1){
 assert.equal(raw,92500926n);assert.equal(center,58205400n);assert.equal(profiles,76048);
 assert.equal(canonicalHash,"d8ed74422b66c4e604e8c189acbaab4b3ee810297ebe71c4de1e539a27edafc8");
 if(max===7){
  assert.equal(open,0);assert.equal(openW,0n);assert.equal(checks,413278);
  assert.deepEqual(count,{3:61865n,4:16805334n,5:892048n,6:58295n,7:2862n});
  assert.deepEqual(groupCount,{3:4347,4:66128,5:5292,6:265,7:16});
 }
}

console.error(JSON.stringify({raw,center,residual,gTotal,idx,profiles,checks,canonicalHash,count,groupCount,open,openW,digest:digest.digest("hex"),openDigest:openDigest.digest("hex"),relevant},(_,x)=>typeof x==="bigint"?String(x):x));
`;
if(process.env.CHECK_DEPS==="1"){
 const model=source("model-control.js").replace('fs.readFileSync(require.resolve("./group-7.js"),"utf8")','source("group-7.js")');
 Function("require","source",model)(local,source);
 const neg=local("./neg-refine.js"), data={};
 for(let m=1;m<=10;m++)for(let l=1;l<=m;l++)data[m+","+l]=neg(m,l);
 const nsrc=source("neg-control.py").replace(/^J=json.loads\(check_output.*$/m,"J=json.loads("+JSON.stringify(JSON.stringify(data))+")");
 process.stdout.write(execFileSync("python3",["-"],{input:nsrc,encoding:"utf8"}));
}
Function("require",pre+work)(local);
