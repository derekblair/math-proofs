const fs=require('fs'),vm=require('vm'),crypto=require('crypto');
const raw=fs.readFileSync(process.env.KERNEL||'./adaptive15.js','utf8');
if(crypto.createHash('sha256').update(raw).digest('hex')!=='1a20332a682a84ee284f5a05069d73d277e7e89d421c3406c5d1440d8c73bf1a')throw Error('kernel changed');
let code=raw.split("const fs=require('fs'), limit")[0].replace("return {modelSets,task};","return {modelSets,task};");
code=code.replace(/function seatsRaw\(A\)\{[\s\S]*?\n\}\nfunction seats\(A\)/,`function seatsRaw(A){
 const n=A.length,l=A.filter(x=>x.length===1).length;
 if(n<=2)return n;
 if(l===2)return n+Number([3,5,7].includes(n)&&A.every(x=>x.length!==2||x[0][1]===x[1][1]));
 const c=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31,32,34,36];
 return Math.min(c[n],Math.floor(1.5*(n+l)-3),l===3&&n>=5?n+1:Infinity,n===13&&l<=4?22:Infinity,n===12&&l<=5?20:Infinity,n===11&&l<=6?19:Infinity);
}
function seats(A)`);
code=code.replace(/function seats\(A\)\{[\s\S]*?\n\}\nfunction branchJobs/,"function seats(A){return seatsRaw(A);}\nfunction branchJobs");
const K=vm.runInNewContext(code+'\nadaptive'), model=K.modelSets(Number(process.env.MAX||6));
function seat(A){
 function subtree(u,p){
  const V=[u];for(const [w] of A[u])if(w!==p)V.push(...subtree(w,u));
  return V;
 }
 const cap=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31,32,34,36];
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

function key(A,centroids,flip){
 function go(v,p){return "("+A[v].filter(([w])=>w!==p).map(([w,s])=>((s===1)!==flip?"+":"-")+go(w,v)).sort().join("")+")";}
 return centroids.map(v=>go(v,-1)).sort()[0];
}
function center(E){
 const adj=Array.from({length:20},()=>[]);
 for(const [u,v] of E){adj[u].push(v);adj[v].push(u);}
 let active=(1<<20)-1;
 while((active&(active-1))&&((active&(active-1))&((active&(active-1))-1))){
  let keep=0;
  for(let i=0;i<20;i++)if((active>>i&1)&&adj[i].filter(v=>active>>v&1).length>1)keep|=1<<i;
  active=keep;
 }
 return adj.map((_,i)=>i).filter(i=>active>>i&1);
}

const E=fs.readFileSync(process.env.SKEL||'SK8.txt','utf8').trim().split('\n').map(line=>{
 const n=line.split(' ').map(Number);if(n.length!==38)throw Error('not a 20-tree');
 return Array.from({length:19},(_,j)=>[n[2*j],n[2*j+1]]);
});
if(E.length!==Number(process.env.SKCOUNT||27881))throw Error('roster incomplete');
const expected=Number(process.env.NROST||E.length), target=Number(process.env.SEATS||38);
const R=fs.readFileSync(process.env.IN||'M32-L8-RESIDUE.txt','utf8').trim().split('\n').filter(Boolean);
const uniq=new Set(), control=[...new Set(R)];if(uniq.size||R.length!==control.length)throw Error('duplicate signed exact mask');
const centers=E.map(center);
const acc={}, miss=fs.openSync(process.env.OUT||'M32-L8-ADAPTIVE-OPEN.ndjson','w');let checked=0,open=0,cold=0;
const widths=(process.env.WIDTHS||'3,4,5,6').split(',').map(Number);
for(const row of R){
 const [i,m]=row.split(' ').map(Number), A=Array.from({length:20},()=>[]);
 if(i<0||i>=expected||m<0||m>=1<<19)throw Error('invalid residue');
 for(const [j,[u,v]] of E[i].entries()){
  const z=(m>>j&1)?1:-1; A[u].push([v,z]);A[v].push([u,-z]);
 }
 const k=key(A,centers[i],false), reverse=key(A,centers[i],true), canon=k<reverse?k:reverse;
 if(uniq.has(canon))continue; uniq.add(canon);
 const z=K.task({A,key:canon},model,widths,target);
 if(z.h){const a=acc[z.h]??=[0,0];a[0]++;a[1]+=z.checked;checked+=z.checked;}
 else {open++;fs.writeSync(miss,JSON.stringify({i,m,key:canon})+'\n');}
 ++cold;
 if(R.length<500||cold%500===0)console.error({cold,open});
}
console.log(JSON.stringify({target,raw:R.length,distinct:uniq.size,acc,checked,open}));
