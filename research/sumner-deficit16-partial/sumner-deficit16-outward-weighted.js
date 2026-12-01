// Exact weighted outward arm replay, grouped by retained positive children and leaf counts.
const M=typeof process==="undefined"?14:Number(process.argv[2]||14);
if(!Number.isInteger(M)||M<1||M>14)throw Error("Outward spend limit must be from 1 to 14");
const U=[0,1,2,4,6,8,10,15,17,19,20,22,23,24,26];
const R=[0,1,2,7,26,107,458,2058,9498,44947,216598,1059952,5251806,26297238,132856766];
const OUT=[1,1,3,10,39,160,702,3177,14830,70678,342860,1686486,8393681,42187148,213828802];
const B=Array.from({length:M+1},()=>[]);
const neg=Array.from({length:M},()=>new Map());
neg[0].set("0,0",{l:0,q:0,c:1});
const related=new Array(M+1).fill(0),center=[...related],arm=[...related],misses=[...related];
let id=0;
const reserve={b:1,l:1,d:0,pos:[],c:1,id:id++};
B[1].push(reserve);
function choose(n,k){
 let product=1;
 for(let j=1;j<=k;j++)product=product*(n+j-1)/j;
 if(!Number.isSafeInteger(product))throw Error("Non-integer or oversized binomial");
 return product;
}
function extendNeg(b,bin){
 const counts=new Map();
 for(const p of bin)counts.set(p.l,(counts.get(p.l)||0)+p.c);
 for(const [l,c] of counts){
  for(let mass=M-1;mass>=b;mass--){
   for(let k=1;k*b<=mass;k++)for(const t of neg[mass-k*b].values()){
    const L=t.l+k*l,Q=Math.min(2,t.q+k), key=L+","+Q;
    const n=t.c*choose(c,k);
    const prev=neg[mass].get(key);
    if(prev)prev.c+=n;
    else neg[mass].set(key,{l:L,q:Q,c:n});
   }
  }
 }
}
function positiveForests(rem,recv,selected=[],min=1,start=0,weight=1,L=0){
 if(rem===0){recv(selected,weight,L);return;}
 for(let b=min;b<=rem;b++)for(let i=b===min?start:0;i<B[b].length;i++){
  const node=B[b][i],max=Math.floor(rem/b);
  for(let k=1;k<=max;k++){
   selected.push(node);
   positiveForests(rem-k*b,recv,selected,b,i+1,weight*choose(node.c,k),L+k*node.l);
  }
  selected.length-=max;
 }
}
function surplus(b,leaves){
 let u=U[b];
 if(b>=3){
  if(leaves===2)u=b+Number([3,5,7].includes(b));
  else{
   u=Math.min(u,Math.ceil(1.5*(b+leaves)-2),4*b-2*leaves-4);
   if(leaves===3&&b>=5)u=Math.min(u,b+1);
   if(leaves>=b-2)u=Math.min(u,2*b-2);
  }
 }
 return u-b;
}
function queue(jobs,N){
 let prefix=0;
 for(const j of jobs.slice().sort((a,b)=>(2*b[0].d-b[1])-(2*a[0].d-a[1]))){
  prefix+=j[0].b;
  if(2*prefix+2*j[0].d-j[1]>2*N)return false;
 }
 return true;
}
function follow(N,i,jobs){
 const k=jobs.length;
 for(const child of N.pos)jobs.push([child,i]);
 const right=jobs.reduce((s,j)=>s+j[0].b,0);
 if(queue(jobs,right)){jobs.length=k;return true;}
 const preceding=jobs.slice(0,k);
 for(let j=0;j<N.pos.length;j++){
  if(j&&N.pos[j]===N.pos[j-1])continue;
  const rest=preceding.concat(N.pos.flatMap((x,l)=>j===l?[]:[[x,i]]));
  if(follow(N.pos[j],i+1,rest)){jobs.length=k;return true;}
 }
 jobs.length=k;
 return false;
}
function classify(t,forest,count){
 related[t]+=count;
 const jobs=[[reserve,0],...forest.map(x=>[x,0])];
 if(queue(jobs,t+1)){center[t]+=count;return;}
 for(let j=1;j<jobs.length;j++){
  if(j>1&&jobs[j][0]===jobs[j-1][0])continue;
  if(follow(jobs[j][0],1,jobs.filter((_,i)=>i!==j))){arm[t]+=count;return;}
 }
 misses[t]+=count;
}
extendNeg(1,B[1]);
for(let b=2;b<=M;b++){
 const result=[];
 let total=0;
 for(let sum=0;sum<b;sum++)positiveForests(sum,(nodes,weight,L)=>{
  const signatures=new Map();
  for(const t of neg[b-1-sum].values()){
   const leaves=L+t.l;
   const d=surplus(b,leaves+Number(t.q+nodes.length===1));
   const key=leaves+","+d;
   const prev=signatures.get(key),count=t.c*weight;
   if(prev)prev.c+=count;
   else signatures.set(key,{b,l:leaves,d,pos:nodes.slice(),c:count,id:id++});
  }
  for(const p of signatures.values()){total+=p.c;if(b===M)classify(M,[p],p.c);else result.push(p);}
 });
 if(total!==R[b])throw Error("Rooted weight disagreement at "+b+" "+total);
 B[b]=result;
 if(b<M)extendNeg(b,result);
}
for(let t=0;t<=M;t++){
 positiveForests(t,(forest,count)=>classify(t,forest,count));
 if(related[t]!==OUT[t])throw Error("Outward weight disagreement at "+t+" "+related[t]);
}
console.log(JSON.stringify({bins:B.map(x=>x.length),related,center,arm,misses}));
