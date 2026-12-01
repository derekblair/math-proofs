"use strict";
function replay(){
 let seed=90155017;
 const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>10)%n;
 const ar=(n,f)=>Array.from({length:n},(_,i)=>f(i));
 const parity=x=>{let p=0;for(;x;x&=x-1)p^=1;return p;};
 const highest=x=>31-Math.clz32(x);
 function walsh(values){
   let a=values.slice();for(let s=1;s<a.length;s*=2)for(let j=0;j<a.length;j+=2*s)for(let k=0;k<s;k++){
    const x=a[j+k],y=a[j+k+s];a[j+k]=x+y;a[j+k+s]=x-y;
   }return a;
 }
 const stats={fixtures:0,coordinateSteps:0,periodRequests:0,verifiedPeriods:0,witnesses:0,noShift:0,shiftQueries:0,exactEnergyChecks:0,blindCrossChecks:0,quotientChecks:0,probeTables:0};
 function solve(A,B){
  const e=new Map();
  for(let c=0;c<A.length;c++){
    const w=walsh(A[c]),z=walsh(B[c]);
    for(let y=0;y<w.length;y++){
      if(w[y]===0n){if(z[y]!==0n)return null;continue;}
      let b=z[y]===w[y]?0:z[y]===-w[y]?1:-1;
      if(b<0)return null;
      let v=y;while(v&&e.has(highest(v))){const [u,a]=e.get(highest(v));v^=u;b^=a;}
      if(!v&&b)return null;
      if(v)e.set(highest(v),[v,b]);
    }
  }
  const dimension=Math.log2(A[0].length);if(e.size!==dimension)throw Error("restriction rank");
  let s=0;
  for(let j=0;j<dimension;j++){
    const [v,b]=e.get(j);
    if(parity(v&s)!==b)s|=1<<j;
  }
  return s;
 }
 function test(values,n){
   const N=1<<n;
   let probe=[0],U=[0];
   const covered=[],selected=[];
   const evals=(c,e,axis)=>axis.map(x=>values[c^e^x]);
   for(let i=0;i<n;i++){
     const e=1<<i,A=probe.map(c=>evals(c,0,U)),B=probe.map(c=>evals(c,e,U));
     stats.probeTables+=2*probe.length;
     const s=solve(A,B);
     const all=U.map((_,a)=>a).filter(a=>A.every((p,j)=>p.every((x,u)=>x===B[j][u^a])));
     if(all.length>1||(all[0]??null)!==s)throw Error("unique shift");
     stats.shiftQueries++;
     let witness=-1;
     if(s!==null){
       stats.periodRequests++;
       const v=e^U[s],energy=(lo,hi)=>{
         let sum=0n;for(let x=lo;x<hi;x++)sum+=(values[x]-values[x^v])**2n;
         stats.exactEnergyChecks++;return sum;
       };
       if(energy(0,N)===0n){covered.push(v);stats.verifiedPeriods++;stats.coordinateSteps++;continue;}
       let lo=0,hi=N;while(lo+1<hi){const m=(lo+hi)>>1;if(energy(lo,m)>0n)hi=m;else lo=m;}
       witness=lo;
       if(values[witness]===values[witness^v])throw Error("witness");
       probe.push(witness);stats.witnesses++;
     }else stats.noShift++;
     U=U.concat(U.map(u=>u^e));selected.push(e);
     if(U.slice(1).some((_,a)=>probe.every(c=>U.every((x,i)=>values[c^x]===values[c^U[i^(a+1)]]))))throw Error("probe period");
     if(probe.length>selected.length+1)throw Error("probe growth");
     stats.blindCrossChecks+=U.length-1;stats.coordinateSteps++;
   }
   let P=new Set([0]);for(const v of covered){if(P.has(v))throw Error("period dependence");for(const p of [...P])P.add(p^v);}
   const literal=ar(N,x=>x).filter(x=>values.every((v,i)=>v===values[i^x]));
   if(literal.length!==P.size||literal.some(x=>!P.has(x)))throw Error("period recovery");
   if(stats.periodRequests>stats.coordinateSteps)throw Error("request budget");
   if(N!==P.size*U.length||new Set(U.flatMap(u=>[...P].map(p=>p^u))).size!==N)throw Error("direct sum");
   for(const threshold of [-3n,0n,2n]){
     if(U.filter(x=>values[x]>=threshold).length*P.size!==values.filter(v=>v>=threshold).length)throw Error("quotient count");
     stats.quotientChecks++;
   }
   stats.fixtures++;
 }
 for(let f=0;f<260;f++){
   const n=2+rnd(8),N=1<<n, d=rnd(n+1);
   let values;
   if(f%5===0){
     const t=rnd(N);values=ar(N,x=>x===t?1n:0n);
   }else if(f%5===1){
     const gates=ar(1+rnd(5),()=>[ar(n,()=>rnd(13)-6),rnd(17)-8,BigInt(rnd(11)-5)]);
     values=ar(N,x=>gates.reduce((s,[a,b,w])=>s+(a.reduce((tot,v,j)=>tot+((x>>j)&1)*v,0)>=b?w:0n),0n));
   }else{
     const masks=ar(d,()=>rnd(N)),q=ar(1<<d,()=>BigInt(rnd(7)-3));
     values=ar(N,x=>q[masks.reduce((s,m,i)=>s+(parity(m&x)<<i),0)]);
   }
   test(values,n);
 }
 return stats;
}
console.log(JSON.stringify(replay()));
