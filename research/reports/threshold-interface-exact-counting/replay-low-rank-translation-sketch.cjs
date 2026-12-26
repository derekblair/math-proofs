'use strict';
console.log((() => {
const ck=(ok,m)=>{if(!ok)throw Error(m)};
const rat=(a,b=1n)=>b<0n?[-a,-b]:[a,b];
const cmp=([a,b],[c,d])=>a*d<c*b?-1:a*d>c*b?1:0;
const add=([a,b],[c,d])=>rat(a*d+c*b,b*d);
const mul=([a,b],x)=>rat(a*x,b);
function sections(T) {
 const A=T.slice().sort(cmp).filter((x,i,all)=>!i||cmp(x,all[i-1])!==0);
 if(!A.length)return [[0n,1n]];
 const out=[add(A[0],[-1n,1n])];
 for(let i=0;i<A.length;i++){
   out.push(A[i]);
   if(i+1<A.length){let [a,b]=add(A[i],A[i+1]);out.push([a,2n*b]);}
 }
 out.push(add(A.at(-1),[1n,1n]));return out;
}
let sectionsTested=0,ties=0;
function ranges(points,gates,top) {
 const lines=points.flatMap(([u,v])=>gates.map(([a,b,c])=>[a,b,c+a*u+b*v]));
 const xs=[];
 for(let i=0;i<lines.length;i++){
  const [a,b,c]=lines[i];if(a&&!b)xs.push(rat(-c,a));
  for(let j=i+1;j<lines.length;j++){
   const [d,e,f]=lines[j],D=a*e-b*d;if(D)xs.push(rat(b*f-c*e,D));
  }
 }
 const residues=new Set();
 for(const x of sections(xs)){
  const ys=lines.filter(([,b])=>b!==0n).map(([a,b,c])=>rat(-a*x[0]-c*x[1],b*x[1]));
  for(const y of sections(ys)){
   let p=0n;sectionsTested++;
   points.forEach(([u,v],i)=>{
    const sig=gates.map(([a,b,c])=>{
     let [z]=add(add(mul(x,a),mul(y,b)),[a*u+b*v+c,1n]);
     if(!z)ties++;return z>=0n;
    });
    if(top(sig))p|=1n<<BigInt(i);
   });
   residues.add(p);
  }
 }
 return [...residues];
}
function reduce(pairs,gates,top,num=1,den=3) {
 const K=pairs.length,D=BigInt(den),U=D+BigInt(num),th=Math.ceil(2*K*num/den);
 const cloud=[],loc=new Map();
 const get=p=>{const k=p.join(",");if(!loc.has(k)){loc.set(k,cloud.length);cloud.push(p);}return loc.get(k);};
 const ids=pairs.map(p=>p.map(get));
 const tr=ranges(cloud,gates,top),M=tr.map(x=>ids.map(([a,b])=>Number((x>>BigInt(a))&1n)-Number((x>>BigInt(b))&1n)));
 const pow=(b,l)=>{let a=[1n];for(let j=0;j<l;j++)a.push(a[j]*b);return a;};
 const A=pow(U,2*th+3*K),B=pow(D,2*th+3*K),C=pow(U*U+D*D,K),P=pow(2n,K);
 const scale=P[K]*A[th+2*K]*B[th+2*K];
 function term(d,m) {
   const e=d-th;
   return P[K-m]*C[m]*A[th+2*K+e-m]*B[th+2*K-e-m];
 }
 const d=M.map(()=>0),remain=M.map(a=>a.filter(Boolean).length);
 let potential=()=>d.reduce((s,v,i)=>s+term(v,remain[i])+term(-v,remain[i]),0n);
 const initial=potential();ck(initial<scale,"fixture does not meet pessimistic threshold");
 const chosen=[];
 for(let i=0;i<K;i++){
  for(let j=0;j<d.length;j++){const x=M[j][i];if(x)remain[j]--;d[j]+=x;}
  const p0=potential();
  for(let j=0;j<d.length;j++)d[j]-=2*M[j][i];
  const p1=potential();
  if(p0<=p1){for(let j=0;j<d.length;j++)d[j]+=2*M[j][i];chosen.push(pairs[i][0]);}
  else chosen.push(pairs[i][1]);
 }
 let max=0;
 for(let j=0;j<M.length;j++){
  const sum=tr[j];const h=chosen.filter(p=>Boolean((sum>>BigInt(get(p)))&1n)).length;
  const q=ids.flat().filter(i=>Boolean((sum>>BigInt(i))&1n)).length;
  ck(2*h-q===d[j],"independent empirical counts");
  ck(Math.abs(d[j])<th,"range error");max=Math.max(max,Math.abs(d[j]));
 }
 ck(potential()<scale,"conditional potential didn't stay below one");
 return {ranges:tr.length,checks:K*tr.length,max,chosen};
}
let seed=0x486fa13;const R=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;};
let fixture=0,rangeChecks=0,maxDiscrepancy=0;
for(let d=1;d<=2;d++)for(let r=0;r<18;r++){
  const cloud=Array.from({length:4+R(5)},()=>[BigInt(R(11)-5),BigInt(d===1?0:R(11)-5)]);
  const gates=Array.from({length:2+R(5)},()=>[BigInt(R(5)-2),BigInt(d===1?0:R(5)-2),BigInt(R(7)-3)]);
  const weights=gates.map(()=>R(9)-4),threshold=R(9)-4;
  const top=bits=>bits.reduce((s,b,i)=>s+(b?weights[i]:0),0)>=threshold;
  const ps=Array.from({length:192},()=>[cloud[R(cloud.length)],cloud[R(cloud.length)]]);
  const q=reduce(ps,gates,top);
  fixture++;rangeChecks+=q.checks;maxDiscrepancy=Math.max(maxDiscrepancy,q.max);
}
let completeRuns=0,fullTraceChecks=0,worstScaledError=0;
for(let dim=1;dim<=2;dim++)for(let rep=0;rep<6;rep++){
 const n=6, K=192;
 const directions=Array.from({length:3},()=>[BigInt(R(5)-2),BigInt(dim===2?R(5)-2:0)]);
 const cols=Array.from({length:n},()=>directions[R(directions.length)]);
 const G=Array.from({length:3+R(3)},()=>[BigInt(R(5)-2),BigInt(dim===2?R(5)-2:0),BigInt(R(11)-5)]);
 const top=s=>s.reduce((a,x,i)=>a^(x?1:0),0)!==0;
 let exact=[[0n,0n]],sketch=Array.from({length:K},()=>[0n,0n]),budget=0;
 for(const [x,y] of cols){
   exact=exact.flatMap(([u,v])=>[[u,v],[u+x,v+y]]);
   const r=reduce(sketch.map(([u,v])=>[[u,v],[u+x,v+y]]),G,top);
   budget+=r.max;sketch=r.chosen;
 }
 const all=[],inds=new Map();
 for(const pt of exact.concat(sketch)){const k=pt.join(",");if(!inds.has(k)){inds.set(k,all.length);all.push(pt)}}
 for(const t of ranges(all,G,top)){
   const inside=p=>Boolean((t>>BigInt(inds.get(p.join(","))))&1n);
   const truth=exact.filter(inside).length,sample=sketch.filter(inside).length;
   const scaled=Math.abs(truth*K-sample*exact.length);
   ck(2*scaled<=budget*exact.length,"tower telescoping");
   fullTraceChecks++;worstScaledError=Math.max(scaled,worstScaledError);
 }
 completeRuns++;
}
return {fixture,rangeChecks,maxDiscrepancy,completeRuns,fullTraceChecks,worstScaledError,sectionsTested,ties};
})());
