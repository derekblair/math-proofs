const fs=require('fs'),vm=require('vm'),crypto=require('crypto');
const raw=fs.readFileSync(process.env.KERNEL||'./adaptive15.js','utf8');
if(crypto.createHash('sha256').update(raw).digest('hex')!=='1a20332a682a84ee284f5a05069d73d277e7e89d421c3406c5d1440d8c73bf1a')throw Error('kernel changed');
let code=raw.split("const fs=require('fs'), limit")[0].replace("return {modelSets,task};","return {modelSets,task};");
code=code.replace(/function seatsRaw\(A\)\{[\s\S]*?\n\}\nfunction seats\(A\)/,`function seatsRaw(A){
 const n=A.length,l=A.filter(x=>x.length===1).length;
 if(n<=2)return n;
 if(l===2)return n+Number([3,5,7].includes(n)&&A.every(x=>x.length!==2||x[0][1]===x[1][1]));
 const c=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31];
 return Math.min(c[n]??(n===17?32:3*n-3),Math.floor(1.5*(n+l)-3),l===3&&n>=5?n+1:Infinity,n===13&&l<=4?22:Infinity,n===12&&l<=5?20:Infinity,n===11&&l<=6?19:Infinity);
}
function seats(A)`);
code=code.replace(/function seats\(A\)\{[\s\S]*?\n\}\nfunction branchJobs/,"function seats(A){return seatsRaw(A);}\nfunction branchJobs");
code=code.replace('.filter(K=>K.vs.length<=h)', '.filter(K=>K.vs.length<=h&&K.vs.includes(0))');
code=code.replace('const values=[...U], hit=[];', "const values=[...U], hit=[];if(target===49&&M.has(0)&&values.length>15)throw Error('a marked-hub proper job exceeded 15');");
const K=vm.runInNewContext(code+'\nadaptive'), model=K.modelSets(Number(process.env.MAX||6));
function seat(A){
 function subtree(u,p){
  const V=[u];for(const [w] of A[u])if(w!==p)V.push(...subtree(w,u));
  return V;
 }
 const cap=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31];
 function capacity(v,p){
  const V=subtree(v,p),X=new Set(V),b=V.length;
  if(b<=2)return [b,b];
  const E=V.map(u=>A[u].filter(([w])=>X.has(w)));
  const L=E.filter(e=>e.length===1).length;
  if(L===2)return [b,b+Number([3,5,7].includes(b)&&E.every(e=>e.length!==2||e[0][1]===e[1][1]))];
  let c=Math.min(cap[b],Math.floor(1.5*(b+L)-3),L===3&&b>=5?b+1:Infinity); if(b===13&&L<=4)c=Math.min(c,22); if(b===12&&L<=5)c=Math.min(c,20); if(b===11&&L<=6)c=Math.min(c,19);
  return [b,c];
 }
 let best=Infinity;
 function go(P,v){
  const F=[...P,v],L=[],R=[];
  for(const [i,u] of F.entries())for(const [w,s] of A[u])if(!F.includes(w)){
   const [b,c]=capacity(w,u);
   (s===-1?L:R).push([b,2*(c-b)+(s===-1?i:F.length-1-i)]);
  }
  function lane(X){
   let used=0,out=0;
   for(const [b,o] of X.sort((a,b)=>b[1]-a[1])){used+=b;out=Math.max(out,2*used+o-1);}
   return out;
  }
  best=Math.min(best,F.length+lane(L)+lane(R));
  for(const [w,s] of A[v])if(s===1)go(F,w);
 }
 for(let v=0;v<A.length;v++)go([],v);
 return best;
}

function key(A){function go(v,p){return "("+A[v].filter(([w])=>w!==p).map(([w,s])=>(s===1?"+":"-")+go(w,v)).sort().join("")+")";}
 return A.map((_,v)=>go(v,-1)).sort()[0];}



function rootedKey(A,r){
 const go=(v,p)=>"("+A[v].filter(([w])=>w!==p).map(([w,z])=>(z===1?"+":"-")+go(w,v)).sort().join("")+")";
 return go(r,-1);
}
const targets=new Map();
const picked=(process.env.LEAVES||"6,7,8,9,10,11,12").split(",").map(Number);
let wanted=0;
for(const l of picked){
 const E=fs.readFileSync(`SK${l}.txt`,"utf8").trim().split("\n").map(x=>{
  const w=x.split(" ").map(Number);if(w.length!==28)throw Error("unknown order15 skeleton");
  return Array.from({length:14},(_,j)=>[w[2*j],w[2*j+1]]);
 });
 const p=`M27-L${l}-H7`;
 const R=fs.readFileSync(p+"-OPEN.ndjson","utf8").split("\n").filter(s=>s.length).map(JSON.parse);
 if(JSON.parse(fs.readFileSync(p+".log","utf8")).open!==R.length)throw Error("literal complement");
 wanted+=R.length;
 for(const lin of R){
  const A=Array.from({length:15},()=>[]);
  for(const [i,[u,v]] of E[lin.i].entries()){
   const s=lin.m>>i&1?1:-1;A[u].push([v,s]);A[v].push([u,-s]);
  }
  const k=key(A), r=key(A.map(a=>a.map(([v,s])=>[v,-s]))), w=k<r?k:r;
  if(w!==lin.key||targets.has(w))throw Error("whole oriented reversal roster");
  targets.set(w,A);
 }
}
let made=0;
const candidates=new Map();
for(const [src,T] of targets)for(const polarity of [-1,1])for(let rt=0;rt<15;rt++){
 const A=Array.from({length:26},()=>[]);
 const add=(u,v,z)=>{A[u].push([v,z]);A[v].push([u,-z]);};
 for(const [u,L] of T.entries())for(const [v,s] of L)if(u<v)add(u+1,v+1,s*polarity);
 add(0,rt+1,1);
 for(let i=16;i<24;i++)add(i,0,1);
 add(0,24,1);add(0,25,1);
 if(A[0].filter(([,s])=>s===-1).length!==8||A[0].filter(([,s])=>s===1).length!==3)throw Error("bad marked template");
 const k=rootedKey(A,0);
 if(!candidates.has(k))candidates.set(k,{A,key:k,src,polarity,rt});
 made++;
}
if(made!==30*wanted||wanted!==targets.size)throw Error("unexpected attachment roster");
const misses=fs.openSync(process.env.OUT||"B15-LIFTS49-H7-OPEN.ndjson","w");
const widths=(process.env.WIDTHS||"3,4,5,6,7").split(",").map(Number);const H={};
let passed=0,checks=0,open=0,cold=0;
for(const q of candidates.values()){
 const ans=K.task(q,model,widths,49);
 if(ans.h){H[ans.h]=(H[ans.h]||0)+1;checks+=ans.checked;passed++;}
 else{open++;fs.writeSync(misses,JSON.stringify(q)+"\n");}
 cold++;if(cold%100===0)console.error({cold,open});
}
console.log(JSON.stringify({gated:true,actual:49,wanted,globalInternalPolarityAndRoot:made,canonicalMarked:candidates.size,passes:passed,H,checks,open}));
