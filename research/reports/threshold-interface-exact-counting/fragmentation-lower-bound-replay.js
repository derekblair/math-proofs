"use strict";
function assert(b,m){if(!b)throw Error(m);}
const range=n=>Array.from({length:n},(_,i)=>i);
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
let seed=0xcf1427f3;function rand(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>11)%k;}
function shuffle(x){for(let i=x.length-1;i>0;i--){const j=rand(i+1);[x[i],x[j]]=[x[j],x[i]];}return x;}
const splitMask=(bits,mask)=>bits.reduce((r,b,i)=>r|(((mask>>i)&1)<<b),0);
function grayOrder(m,S){
 const complement=range(m).filter(i=>!S.includes(i));
 return range(1<<S.length).flatMap(q=>{
  const active=splitMask(S,q^(q>>1));
  return range(1<<complement.length).map(z=>active|splitMask(complement,z));
 });
}
function sideBudget(m,groups,canonical){
 const N=1<<m;
 let active=0, record=Array(N).fill(1);
 let opt=N;
 for(const ids of groups){
   const mask=ids.reduce((v,z)=>v|(1<<z),0);
   active|=mask;
   const order=canonical?grayOrder(m,ids):shuffle(range(N));
   const diff=order.slice(1).map((y,n)=>(y^order[n])&mask);
   assert(diff.filter(Boolean).length>=2**ids.length-1,'did not cover all signatures');
   for(let x=0;x<N;x++)record[x]*=1+diff.filter(d=>d&~x).length;
   opt*=((1<<ids.length)+1)/2;
 }
 const minProxy=range(N).map(x=>2**pop(active&~x));
 assert(record.every((d,x)=>d>=minProxy[x]),'pointwise pattern bound failed');
 const sum=record.reduce((s,t)=>s+t,0);
 assert(sum>=opt,'random family broke record bound');
 if(canonical)assert(sum===opt,'Gray family does not attain optimum');
 const descend=range(N).sort((a,b)=>record[b]-record[a]);
 const decline=[0];for(const x of descend)decline.push(decline.at(-1)+record[x]);
 const bound= N*(2**(pop(active)-groups.length))/2;
 for(let F=0;F<=N;F++)
  assert(sum-decline[F]+N*F>=bound,'fallback route broke family bound');
 return {sum,active:pop(active),r:groups.length,lower:minProxy.reduce((a,b)=>a+b,0),record,decline};
}
let structures=0,gray=0,capBudgets=0,tieCase=0;
for(let trial=0;trial<720;trial++){
 const m=2+rand(6),N=1<<m,slots=range(1+rand(m)).map(()=>[]);
 const side=slots.map(()=>rand(2));
 for(const i of range(m))slots[rand(slots.length)].push(i);
 const R=slots.filter((G,i)=>G.length&&side[i]===0),L=slots.filter((G,i)=>G.length&&side[i]===1);
 const right=sideBudget(m,R,false),left=sideBudget(m,L,false);
 const bestR=sideBudget(m,R,true),bestL=sideBudget(m,L,true);
 if(R.every(g=>g.length===1)&&L.every(g=>g.length===1)&&bestR.active===bestL.active){
  assert(bestR.sum===bestR.lower&&bestL.sum===bestL.lower,'singleton equality failed');tieCase++;
 }
 for(let i=0;i<18;i++){
  const F=rand(N+1),G=rand(N+1);
  const exactBrute=N*F+(N-F)*G;
  const work=right.sum-right.decline[F]+left.sum-left.decline[G]+exactBrute;
  assert(2*work>=right.lower+left.lower,'fallback pointwise lower bound');
  assert(work*2>=N*2**(right.active-right.r),'fallback family right');
  assert(work*2>=N*2**(left.active-left.r),'fallback family left');
  capBudgets++;
 }
 structures++;gray+=2;
}
function allSplits(m){
 const n=2*m,N=1<<m,full=(1<<n)-1;
 const gates=range(n).flatMap(i=>range(i).map(j=>[i,j]));
 const base=1n<<BigInt(gates.length);
 let sectors=0,pairs=0;
 for(let split=0;split<=full;split++)if(pop(split)===m&&(split&1)){
  const L=range(n).filter(i=>split>>i&1),R=range(n).filter(i=>!(split>>i&1)),P=range(N).map(y=>splitMask(R,y)),Q=range(N).map(x=>splitMask(L,x));
  const cross=gates.flatMap(([i,j],k)=>((split>>i&1)===(split>>j&1))?[]:[{i,j,k}]);
  const groups=range(4).map(()=>[]);for(const g of cross)groups[rand(4)].push(g);
  for(let u=0;u<4;u++){
   const xAxis=u<2?Q:P,yAxis=shuffle((u<2?P:Q).slice()),edges=groups[u];
   const code=z=>edges.reduce((s,{i,j,k})=>s+((z>>i&1)||(z>>j&1)?1n<<BigInt(k):0n),0n);
   const raw=z=>base*BigInt(pop(z)%4-2)+code(z);
   for(const x of xAxis)for(let j=1;j<yAxis.length;j++){
     const a=x|yAxis[j-1],b=x|yAxis[j];
     if(code(a)!==code(b))assert(raw(a)!==raw(b),'original score cancelled auxiliary change');
     pairs++;
   }
  }
  sectors++;
 }
 return {sectors,pairs};
}
const balanced=[allSplits(3),allSplits(4),allSplits(5)];
console.log(JSON.stringify({structures,gray,capBudgets,tieCase,balanced}));

let prunedBudgets=0;
for(let tr=0;tr<600;tr++){
 const m=2+rand(6),N=1<<m,keep=shuffle(range(N)).slice(0,1+rand(N)),fY=N-keep.length;
 const a=rand(m+1), selected=shuffle(range(m)).slice(0,a), groups=range(1+rand(m)).map(()=>[]);
 selected.forEach(i=>groups[rand(groups.length)].push(i));
 const fam=groups.filter(x=>x.length), r=fam.length;
 const masks=fam.map(g=>g.reduce((s,i)=>s|(1<<i),0));
 const bits=masks.reduce((s,x)=>s|x,0);
 const single=masks.map(M=>{
  const order=shuffle(keep.slice());
  return order.slice(1).map((y,j)=>(order[j]^y)&M);
 });
 const volume=range(N).map(x=>single.reduce((p,ds)=>p*(1+ds.filter(z=>z&~x).length),1));
 const fX=rand(N+1),omit=new Set(shuffle(range(N)).slice(0,fX));
 const expected=range(N).reduce((a,x)=>a+2**pop(bits&~x),0);
 const got=volume.reduce((a,v,x)=>a+(omit.has(x)?0:v),0)+N*fX+(N-fX)*fY;
 assert(got>=expected,'shared-axis pruning evaded all-r bound');
 assert(2*got>=N*2**(a-r),'shared-axis pruning evaded small-r bound');
 prunedBudgets++;
}
console.log(JSON.stringify({prunedBudgets}));
