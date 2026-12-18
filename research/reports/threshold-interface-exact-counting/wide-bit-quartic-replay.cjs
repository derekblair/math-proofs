'use strict';
const assert=require('node:assert/strict');
let rng=0xf78e2dac;
const rnd=n=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return (rng>>>9)%n;};
const P=65537n;
const mod=x=>((x%P)+P)%P;
const randInt=bits=>(BigInt(rnd(1000)-500)<<BigInt(bits))+BigInt(rnd(20000)-10000);
function signedBits(p,v,H,j){
 const u=Number((v+H)>>BigInt(j)&1n),b=Number(H>>BigInt(j)&1n);
 return u*p+(1-p)*b;
}
function digitProgram(factors,target,H){
 const m=factors.length,S=target+BigInt(m)*H,U=2n*BigInt(m)*H;
 if(S<=0n||S>U)return {constant:Number(S<=0n),labels:[],carry:0,columns:0};
 let bits=1,B=2n;while(B<=BigInt(m+1)){B*=2n;bits++;}
 let L=1,V=B;while(V<=U){V*=B;L++;}
 const Z=V-S,raw=[];
 for(let j=0;j<L;j++){
   const col=[];
   for(let p=0;p<bits;p++)col.push(factors.reduce((a,[u,w])=>a+signedBits(u,w,H,bits*j+p),0));
   const r0=col.reduceRight((s,x)=>2n*s+BigInt(x),0n);
   raw.push(r0+((Z>>BigInt(bits*j))&(B-1n)));
 }
 const exact=factors.reduce((a,[u,v])=>a+BigInt(u)*v,0n);
 let c=0n;
 const states=[];
 for(let j=0;j<L;j++){
   const a=raw[j]%B+(j?raw[j-1]/B:0n);
   const g=a>=B,p=a===B-1n;assert(!g||!p);
   c=(raw[j]+c)/B;
   states.push({g,p});
 }
 const boundary=raw.at(-1)<B;
 const branches=[[Number(!boundary)],...states.map(({g},j)=>
  [Number(boundary),Number(g),...states.slice(j+1).map(x=>Number(x.p))])];
 const count=branches.reduce((a,b)=>a+Number(b.every(Boolean)),0);
 assert.equal(count,Number(exact>=target));assert.equal(count,Number(c>0n));
 return {constant:undefined,labels:branches,carry:count,columns:L*bits};
}
let ands=0,wrong=0,guaranteed=0,terms=0;
function sampleAND(b,rounds){
 let prod=1n,hit=false;
 outer: for(let j=0,p=1;p<2*b.length;j++,p*=2)for(let k=0;k<rounds;k++){
   let tot=0;for(const a of b)if(!a&&rnd(p)===0)tot++;
   if(tot===1)hit=true;
   prod=mod(prod*(1n-BigInt(tot)));terms++;
   if(prod===0n)break outer;
 }
 if(hit){assert.equal(prod,0n);guaranteed++;}
 if(b.every(Boolean))assert.equal(prod,1n);
 if(prod!==BigInt(Number(b.every(Boolean))))wrong++;
 ands++;
 return prod;
}
function evalProgram(u,rounds){
 if(u.constant!==undefined)return BigInt(u.constant);
 return mod(u.labels.reduce((s,a)=>s+sampleAND(a,rounds),0n));
}
let variableCases=0,blocks=0,thresholdTies=0,columns=0,modes=0;
for(let f=0;f<44;f++){
 const a=3+rnd(5),b=3+rnd(5),s=2+rnd(3),r=4+rnd(5),K=3,H=1n<<315n;
 const A=Array.from({length:K},()=>Array.from({length:a},()=>randInt(250)));
 const B=Array.from({length:K},()=>Array.from({length:b},()=>randInt(250)));
 const tags=Array.from({length:a},()=>Array.from({length:b},()=>rnd(K)));
 const S=Array.from({length:s},()=>Array.from({length:r},(_,t)=>[
   Array.from({length:t%2?b:a},()=>rnd(2)),
   Array.from({length:t%2?a:b},()=>randInt(240+rnd(28)))
 ]));
 for(let x=0;x<a;x++)for(let y=0;y<b;y++){
  const j=tags[x][y],h=A[j][x]+B[j][y];
  const t=S[0].reduce((c,[u,v],i)=>c+BigInt(u[i%2?y:x])*v[i%2?x:y],h)+BigInt(rnd(3)-1);
  const tests=S.map((row,z)=>{
   const fs=row.map(([u,v],i)=>[u[i%2?y:x],v[i%2?x:y]]);
   const sum=fs.reduce((p,[u,v])=>p+BigInt(u)*v,0n)+h;
   if(sum===t)thresholdTies++;
   const p=digitProgram([...fs,[1,A[j][x]],[1,B[j][y]]],t,H);
   assert.equal(p.constant??p.carry,Number(sum>=t));
   const q=digitProgram(fs,t-h,H);
   assert.equal(q.constant??q.carry,p.constant??p.carry);
   variableCases++;columns+=p.columns;return p;
  });
  const truth=tests.reduce((a,p)=>a+(p.constant??p.carry),0);
  const vals=Array.from({length:7},()=>Number(mod(tests.reduce((a,p)=>a+evalProgram(p,55),0n))));
  vals.sort((a,b)=>a-b);
  assert.equal(vals[3],truth);
  modes++;blocks++;
 }
}
const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
function compileQuartic(forms,X,Y,Z){
 const xms=(1<<X)-1,yms=((1<<Y)-1)<<X,zms=((1<<Z)-1)<<(X+Y);
 const A=new Map(),B=new Map(),J=[];
 for(const [mask,c] of forms){
  const mx=mask&xms,my=mask&yms;
  if(pop(mx)<=1){
   const u=A.get(mx)??[];u.push([mask^mx,c]);A.set(mx,u);
  }else if(pop(my)<=1){
   const u=B.get(my)??[];u.push([mask^my,c]);B.set(my,u);
  }else {
   assert.equal(pop(mx),2);assert.equal(pop(my),2);assert(!(mask&zms));J.push([mask,c]);
  }
 }
 return {A,B,J};
}
const value=(ms,p)=>ms.reduce((s,[m,v])=>s+((m&p)===m?v:0n),0n);
let quartic=0,quarticInputs=0,highTerms=0,quarticTies=0;
for(let r=0;r<80;r++){
 const X=2+rnd(3),Y=2+rnd(3),Z=1+rnd(3),n=X+Y+Z;
 const M=[...Array(1<<n).keys()].filter(a=>pop(a)<=4);
 const forms=M.map(x=>[x,randInt(60+rnd(180))]);
 const f=compileQuartic(forms,X,Y,Z);highTerms+=f.J.length;
 const target=value(forms,rnd(1<<n));
 let count=0,reference=0;
 for(let x=0;x<1<<X;x++)for(let y=0;y<1<<Y;y++){
  const q=x|(y<<X),h=value(f.J,q);
  for(let z=0;z<1<<Z;z++){
   const a=q|(z<<(X+Y)),u=[];
   for(const [k,t] of [...f.A,...f.B])u.push([Number((k&a)===k),value(t,a)]);
   assert(u.length<=X+Y+2);
   assert.equal(h+u.reduce((s,[b,v])=>s+BigInt(b)*v,0n),value(forms,a));
   const p=digitProgram(u,target-h,1n<<315n);
   count+=p.constant??p.carry;
   const chk=value(forms,a);
   reference+=Number(chk>=target);quarticTies+=Number(chk===target);quarticInputs++;
  }
 }
 assert.equal(count,reference);quartic++;
}
console.log(JSON.stringify({variableCases,blocks,thresholdTies,columns,modes,ands,wrong,guaranteed,terms,quartic,quarticInputs,quarticTies,highTerms}));

function lift(t,b){
 const M=1n<<BigInt(b),a=BigInt(t);
 let u=1n, c=1n, pow=1n;
 for(let j=1;j<b;j++){
  c=c*BigInt(b+j-1)/BigInt(j);pow=pow*a%M;u=(u+c*pow)%M;
 }
 let z=1n;
 for(let k=0;k<b;k++)z=z*(1n-a)%M;
 return ((1n-z*u)%M+M)%M;
}
let liftChecks=0,FChecks=0,roundBlocks=0;
for(let b=1;b<=100;b++)for(let z=0;z<50;z++){
 const a=randInt(75+rnd(50));assert.equal(lift(a,b),a&1n);liftChecks++;
}
const walsh=(a,v)=>1-2*(pop(a&v)%2);
const truthMaj=(x,l)=>Number(pop(x)*2>l);
for(let l=1;l<=9;l+=2){
 const W=1<<l,C=Array.from({length:W},(_,a)=>[...Array(W).keys()].reduce((s,v)=>s+truthMaj(v,l)*walsh(a,v),0));
 for(let z=0;z<W;z++){
  assert.equal(C.reduce((u,c,a)=>u+c*walsh(a,z),0),W*truthMaj(z,l));FChecks++;
 }
}
const l=3,Q=1<<l,seedN=16,sBits=3,rBits=12,bBits=l+rBits+sBits+2,M=1n<<BigInt(bBits);
const C=Array.from({length:Q},(_,a)=>[...Array(Q).keys()].reduce((s,v)=>s+truthMaj(v,l)*walsh(a,v),0));
const cache=new Map();
function extraLift(t){
  if(!cache.has(t))cache.set(t,Number(lift(t,bBits)));
  return cache.get(t);
}
for(let test=0;test<25;test++){
 const labels=Array.from({length:1<<sBits},()=>rnd(2));
 let accumulator=0,maxErrs=0;
 for(const target of labels){
  const bad=rnd(seedN);
  const base=Array.from({length:seedN},(_,j)=>2*(rnd(50)-25)+(target^(j===bad?1:0)));
  let e=0;
  for(let seed=0;seed<1<<rBits;seed++){
   const vals=Array.from({length:l},(_,j)=>base[(seed>>(4*j))&15]);
   let numer=0;
   for(let a=0;a<Q;a++){
     let t=0;for(let j=0;j<l;j++)if(a>>j&1)t+=vals[j];
     numer+=C[a]*(1-2*extraLift(t));
   }
   assert(numer===0||numer===Q);
   if(numer!==Q*target)e++;
   accumulator+=numer;
  }
  maxErrs=Math.max(maxErrs,e);
 }
 assert(maxErrs<=46);
 const lifted=BigInt(accumulator)%M;
 assert.equal(Math.round(Number(lifted)/((1<<rBits)*Q)),labels.reduce((a,b)=>a+b,0));
 roundBlocks++;
}
console.log(JSON.stringify({liftChecks,FChecks,roundBlocks,cachedLifts:cache.size}));

