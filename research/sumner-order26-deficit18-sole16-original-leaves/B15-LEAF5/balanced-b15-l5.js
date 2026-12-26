const fs=require('fs'),vm=require('vm'),crypto=require('crypto');
const raw=fs.readFileSync(process.env.KERNEL||'./adaptive15.js','utf8');
if(crypto.createHash('sha256').update(raw).digest('hex')!=='1a20332a682a84ee284f5a05069d73d277e7e89d421c3406c5d1440d8c73bf1a')throw Error('kernel changed');
let code=raw.split("const fs=require('fs'), limit")[0].replace("return {modelSets,task};","return {modelSets,task};");
code=code.replace(/function seatsRaw\(A\)\{[\s\S]*?\n\}\nfunction seats\(A\)/,`function seatsRaw(A){
 const n=A.length,l=A.filter(x=>x.length===1).length; if(n>=15)throw Error("nonproper target size");
 if(n<=2)return n;
 if(l===2)return n+Number([3,5,7].includes(n)&&A.every(x=>x.length!==2||x[0][1]===x[1][1]));
 const c=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31];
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



const data=fs.readFileSync('SK5.txt','utf8').trim().split('\n');
if(data.length!==616)throw Error('order15 leaf5 unsigned');
let props=0,checks=0,dir=0,miss=0,C={};
for(const x of data){
 const z=x.split(' ').map(Number);
 if(z.length!==28)throw Error('order15');
 const E=Array.from({length:14},(_,i)=>[z[2*i],z[2*i+1]]),T=Array.from({length:15},()=>[]);
 for(const [u,v] of E){T[u].push(v);T[v].push(u);}
 const state=[];
 const visit=(u,p,c)=>{state[u]=c;for(const w of T[u])if(w!==p)visit(w,u,1-c);};
 visit(0,-1,0);
 const s=state.filter(x=>x===1).length,ls=state.filter((x,i)=>x===1&&T[i].length===1).length;
 if(!(s===7&&ls===1||s===8&&ls===4))continue;
 const A=T.map((X,u)=>X.map(v=>[v,state[u]?-1:1])); props++;
 if(seat(A)<=26){dir++;continue;}
 const k=key(A),r=key(A.map(K=>K.map(([v,d])=>[v,-d]))), q=K.task({A,key:k<r?k:r},model,[3,4,5,6,7,8].filter(i=>i<=Number(process.env.MAX||6)),26);
 if(q.h){checks+=q.checked;C[q.h]=(C[q.h]||0)+1;}
 else{miss++;console.error(JSON.stringify({A,key:k<r?k:r}));}
}
console.log(JSON.stringify({target:26,shapes:data.length,balanced:props,direct:dir,h:C,checks,miss}));
