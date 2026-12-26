'use strict';
const seq=n=>Array.from({length:n},(_,i)=>i);
const fact=r=>seq(r).reduce((s,i)=>s*BigInt(i+1),1n);
function family(r){
 const L=2n**BigInt(2*r+3)*BigInt(r*(r+1)),A=L**BigInt(r)*fact(r);
 const w=seq(r+1).map(j=>{
   let u=1n,v=1n;
   for(let i=0;i<=r;i++)if(i!==j){u*=1n-L*BigInt(i);v*=-1n-L*BigInt(i);}
   const c=fact(r)/(fact(j)*fact(r-j));
   return (r-j)%2?c*(u-v):c*(v-u);
 });
 const terms=[[1n,A],[-1n,-A],...w.map((a,j)=>[L*BigInt(j),a])];
 const mass=terms.reduce((s,[_,a])=>a>0n?s+a:s,0n);
 let q=1n;while(q<(2n**BigInt(r+3))*mass)q*=2n;
 const K=(q-1n)/mass, rem=q-K*mass;
 const positive=terms.filter(([,a])=>a>0n).map(([x,a])=>[x,a*K]);
 const negative=terms.filter(([,a])=>a<0n).map(([x,a])=>[x,-a*K]);
 const lo=positive.reduce((s,[x,a])=>x<=0n?s+a:s,0n), c=(lo+rem)%2n===0n?1n:0n;
 for(const X of [positive,negative]){X.push([0n,rem-c]);if(c)X.push([1n,c]);}
 return {L,A,terms,q,positive,negative};
}
const nth=(A,r)=>A.reduce((s,[v,a])=>s+a*v**BigInt(r),0n);
let moments=0,packed=0;
for(let r=1;r<=30;r++){
 const d=family(r),{positive,negative,q}=d;
 for(let p=0;p<=r;p++){if(nth(positive,p)!==nth(negative,p))throw Error('moment');moments++;}
 if(nth(positive,0)!==q||nth(negative,0)!==q)throw Error('uniform mass');
 const pos=X=>X.reduce((s,[x,a])=>x>=1n?s+a:s,0n),g=pos(positive)-pos(negative);
 if(g*(2n**BigInt(r+1))<q*(2n**BigInt(r+1)-1n)||((q-pos(positive))%2n)!==1n)throw Error('gap or periods');
 if(r===1){
   const table=positive.flatMap(([x,a])=>seq(Number(a)).map(()=>x>=1n));
   if(table.length!==Number(q))throw Error('atoms');
   for(let t=1;t<Number(q);t++){
     if(!table.some((v,i)=>v!==table[i^t]))throw Error('period');
     packed++;
   }
 }
}
console.log({moments,nonzeroPeriodChecks:packed,families:30});
