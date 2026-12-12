
"use strict";
const ck=(b,msg)=>{if(!b)throw Error(msg);};
const abs=x=>x<0?-x:x;
let seed=246093;
const rng=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%m;};
const signed=b=>rng(2*b+1)-b;
const fl=(x,a)=>Math.floor(x/a);
const dot=(a,z)=>a[0]+z.reduce((t,y,i)=>t+y*a[i+1],0);
const l1=a=>a.reduce((t,y)=>t+abs(y),0);
const mod=(x,p)=>((x%p)+p)%p;
const bits=(i,n)=>Array.from({length:n},(_,j)=>(i>>j)&1);
const primes=[5,7,11,13,17,19,23,29,31,37,41,43,47];
let cases=0,gradesChecked=0,pairsChecked=0,modularChecks=0,canonicalWitnesses=0,wrongTuples=0,expandedSquares=0,committeeChecks=0,primeDivBoundChecks=0;
function pack(a,b){
 // Returns equation a(z)+D*b(z)=0 using |a(z)|≤||a||_1.
 const D=l1(a)+1;return a.map((c,i)=>c+D*b[i]);
}
function grades(a){
 const K=a.length,L=Math.ceil(Math.log2(l1(a)+1))+1, out=[];
 for(let k=0;k<=L;k++){
  const u=a.map(x=>fl(x,2**k));
  for(let i=0;i<=K;i++){
   const f=u.slice();f[0]-=i;
   if(k===0){out.push(f);continue;}
   const p=a.map(x=>fl(x,2**(k-1)));
   for(let j=K+1;j<=3*K;j++){
    const g=p.slice();g[0]-=j;
    out.push(pack(f,g));
   }
  }
 }
 return out;
}
function signedDigits(a,R){
 const L=Math.max(1,...a.map(x=>Math.ceil(Math.log(abs(x)+1)/Math.log(R))));
 return Array.from({length:L},(_,l)=>a.map(c=>Math.sign(c)*(Math.floor(abs(c)/R**l)%R)));
}
function residualForms(d,R,s,q){
 const cb=Math.ceil(Math.log2(2*s+1)),L=d.length;
 return d.map((a,l)=>{
  const A=a.concat(Array((L-1)*cb).fill(0));
  if(l>0){A[0]-=s;for(let i=0;i<cb;i++)A[a.length+(l-1)*cb+i]+=2**i;}
  if(l<L-1){A[0]+=R*s;for(let i=0;i<cb;i++)A[a.length+l*cb+i]-=R*2**i;}
  return A;
 });
}
function squareAndVotes(A,z){
 let poly=0,count=0,off=0;
 const x=[1,...z];
 for(const a of A)for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++){
  const w=-a[i]*a[j]*(i===j?1:2), t=x[i]*x[j];
  poly+=w*t;
  if(w>=0)count+=w*t;
  else {count+=(-w)*(1-t);off+=-w;}
 }
 return [poly,count-off];
}
for(let trial=0;trial<40;trial++){
 const n=3+rng(3),m=2+rng(3), b=Math.ceil(Math.log2(m+2));
 const gates=Array.from({length:m},()=>Array.from({length:n+1},()=>signed(3)));
 const top=Array.from({length:m+1},()=>signed(10));
 const gt=grades(top), gb=gates.map(grades);
 for(let w=0;w<(1<<n);w++){
  const x=bits(w,n), z=gates.map(a=>+(dot(a,x)>=0));
  const val=dot(top,z);
  const tg=gt.filter(a=>dot(a,z)===0);
  ck(tg.length===+(val>=0),"disjoint original top");++gradesChecked;
  for(let i=0;i<m;i++){
   ck(gb[i].filter(a=>dot(a,x)===0).length===z[i],"bottom split");++gradesChecked;
  }
  for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){
   // Restrict to possible zero-grade pair components; use packed equality and exact adjacent thresholds.
   const vi=gb[i].find(a=>dot(a,x)===0)||gb[i][0], vj=gb[j].find(a=>dot(a,x)===0)||gb[j][0];
   const J=dot(pack(vi,vj),x);
   ck((+(J>=0)-+(J>=1))===z[i]*z[j],"bottom pair");++pairsChecked;
  }
  const chosen=[...tg,gt[rng(gt.length)],gt[rng(gt.length)]];
  for(const a of chosen){
   const Q=dot(a,z);
   const divs=primes.filter(p=>Q%p===0).length;
   if(Q) {ck(divs<=Math.log2(abs(Q)),"prime divisor count");++primeDivBoundChecks;}
   for(let t=0;t<2;t++){
    const p=primes[rng(primes.length)], r=a.map(c=>mod(c,p)), R=2**(1+rng(3));
    let how=0,qwin=-1;
    for(let q=0;q<(1<<b);q++)if(dot(r,z)===p*q){how++;qwin=q;}
    ck(how===+(Q%p===0),"unique modular quotient");++modularChecks;
    const q=qwin>=0?qwin:rng(1<<b), a0=r.concat(bits(0,b).map((_,j)=>-p*2**j)), z0=z.concat(bits(q,b)), s=a0.length;
    const d=signedDigits(a0,R), L=d.length, cb=Math.ceil(Math.log2(2*s+1));
    const form=residualForms(d,R,s,q);
    const D0=d.map(a=>dot(a,z0));
    const W=D0.reduce((v,d,l)=>v+d*R**l,0);
    ck(W===dot(a0,z0),"signed input digits");
    const carry=[0];let consistent=true;
    for(let l=0;l<L;l++){
     if((D0[l]+carry[l])%R!==0){consistent=false;break;}
     carry.push((D0[l]+carry[l])/R);
    }
    if(consistent&&carry[L]!==0)consistent=false;
    ck(consistent===(W===0),"canonical carry iff");
    if(consistent)++canonicalWitnesses;
    const cvec=Array.from({length:L-1},(_,i)=>consistent?carry[i+1]:rng(1<<cb)-s);
    if(consistent)ck(cvec.every(x=>abs(x)<=s),"carry bound");
    for(let j=-1;j<Math.min(cvec.length,3);j++){
     const e=cvec.slice();
     if(j>=0)e[j]=((e[j]+s+1)%(1<<cb))-s;
     const z1=z0.concat(e.flatMap(v=>bits(v+s,cb)));
     const score=-form.reduce((sum,f)=>sum+dot(f,z1)**2,0);
     ck((score>=0)===(consistent&&j===-1),"square threshold");++expandedSquares;
     if(j>=0)++wrongTuples;
     const [u,v]=squareAndVotes(form,z1);
     ck(u===score&&v===score,"unweighted copy vote");
    }
   }
  }
 }
 ++cases;
}
// Primary uniform GHR trick: exact disjoint grade score, committee over tiny primes.
const above=[-1,3,-2], e=grades(above);
const kept=e.filter(a=>[0,1,2,3].some(x=>dot(a,bits(x,2))===0));
// Extraneous never-zero grades are omitted in this finite check only.
const B=Math.max(...kept.map(x=>Math.ceil(Math.log2(l1(x)+1))));
const K=kept.length*B+10;
const P=[];for(let p=2;P.length<K;p++)if(!P.some(d=>p%d===0))P.push(p);
for(let x=0;x<4;x++){
 const z=bits(x,2), target=+(dot(above,z)>=0);let votes=0;
 for(const a of kept)for(const p of P){
  const r=a.map(v=>mod(v,p)), s=dot(r,z);
  const g=[0,1,2,3].reduce((t,q)=>t+(+(s>=q*p))-(+(s>=q*p+1)),0);
  ck(g===+(dot(a,z)%p===0),"modular unit majority grade");votes+=g;++committeeChecks;
 }
 ck(votes>=K*target&&votes<K*(target+1),"committee separation");
}
console.log(JSON.stringify({cases,gradesChecked,pairsChecked,modularChecks,canonicalWitnesses,wrongTuples,expandedSquares,committeeChecks,primeDivBoundChecks}));
