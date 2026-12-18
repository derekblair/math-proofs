const fs=require('fs'),vm=require('vm'),crypto=require('crypto');
const raw=fs.readFileSync(process.env.KERNEL||'./adaptive15.js','utf8');
if(crypto.createHash('sha256').update(raw).digest('hex')!=='1a20332a682a84ee284f5a05069d73d277e7e89d421c3406c5d1440d8c73bf1a')throw Error('kernel changed');
let code=raw.split("const fs=require('fs'), limit")[0].replace("return {modelSets,task};","return {modelSets,task};");
code=code.replace(/function seatsRaw\(A\)\{[\s\S]*?\n\}\nfunction seats\(A\)/,`function seatsRaw(A){
 const n=A.length,l=A.filter(x=>x.length===1).length;
 if(n<=2)return n;
 if(l===2)return n+Number([3,5,7].includes(n)&&A.every(x=>x.length!==2||x[0][1]===x[1][1]));
 const c=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31];
 return Math.min(c[n],Math.floor(1.5*(n+l)-3),l===3&&n>=5?n+1:Infinity,n===13&&l<=4?22:Infinity,n===12&&l<=5?20:Infinity,n===11&&l<=6?19:Infinity);
}
function seats(A)`);
code=code.replace(/function seats\(A\)\{[\s\S]*?\n\}\nfunction branchJobs/,"function seats(A){return seatsRaw(A);}\nfunction branchJobs");
const K=vm.runInNewContext(code+'\nadaptive'), model=K.modelSets(6);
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

const nreal=17, rooted=[[],[[]]];
for(let n=2;n<=17;n++){
 const pool=rooted.flatMap((z,b)=>z.map(t=>[b,t]));const P=[];
 function f(r,j,z){if(!r){P.push(z);return;}
  for(let i=j;i<pool.length;i++){const [b,w]=pool[i];if(b>r)break;f(r-b,i,z.concat([w]));}
 }
 f(n-1,0,[]);rooted[n]=P;
}
function skels(n){
 const R=new Map();
 for(const t of rooted[n]){
  const A=[];function walk(t,p){const v=A.length;A.push([]);if(p>=0){A[p].push(v);A[v].push(p);}for(const s of t)walk(s,v);}
  walk(t,-1);
  function key(u,p){return "("+A[u].filter(w=>w!==p).map(w=>key(w,u)).sort().join("")+")";}
  const code=A.map((_,u)=>key(u,-1)).sort()[0];
  R.set(code,A);
 }
 return [...R.values()];
}

function key(A){function go(v,p){return "("+A[v].filter(([w])=>w!==p).map(([w,s])=>(s===1?"+":"-")+go(w,v)).sort().join("")+")";}
 return A.map((_,v)=>go(v,-1)).sort()[0];}
const n=17, targets=skels(n);const missing=[]; let all=0,direct=0,checks=0;const H={};for(const A0 of targets){
 if(A0.filter(x=>x.length===1).length!==7)continue;
 const color=[], put=(u,p,c)=>{color[u]=c;for(const v of A0[u])if(v!==p)put(v,u,1-c);};put(0,-1,0);
 const g=color.filter(x=>x===1).length, l=color.filter((x,u)=>x===1&&A0[u].length===1).length;
 if(!(g===8&&l===2||g===9&&l===5))continue;
 const A=A0.map((X,u)=>X.map(v=>[v,color[u]===1?-1:1]));all++;
 if(seat(A)<=32){direct++;continue;}
 const k=key(A),q=K.task({A,key:k},model,[3,4,5,6],32);
 if(q.h){H[q.h]=(H[q.h]||0)+1;checks+=q.checked;}
 else missing.push({A,key:k});
}
const summary={underlying:targets.length,all,direct,H,checks,missing:missing.length};console.log(JSON.stringify(summary));fs.writeFileSync("ANTIDIRECTED-M32-MISSING.json",JSON.stringify(missing));