// Exact fixed-three row-hull certificate, n=4..35; no bit-word encodings.

"use strict";
// Number counts are exact integers below 2^53; log and residual proofs use BigInt.
const F=1n<<44n;
function logFloor(v,d) {
 if(v<d||v>2n*d)throw Error("range");
 const t=(v-d)*F/(v+d), r=t*t/F;
 let power=t, s=0n;
 for(let k=0;k<16;k++){s+=power/BigInt(2*k+1);power=power*r/F;}
 return 2n*s;
}
const ln2=logFloor(2n,1n);
function log2Bounds(n) {
 let e=0n,d=1n,x=BigInt(n);
 while(x>=2n*d){d*=2n;e++;}
 const q=logFloor(x,d), upper=q+200n;
 return [e*F+q*F/(ln2+200n),e*F+(upper*F+ln2-1n)/ln2];
}
const C2=n=>n*(n-1)/2;
const C3=n=>n*(n-1)*(n-2)/6;
function mixed(r){return r.slice(1,7).reduce((a,b)=>a+b,0);}
function momentCounts(j,l,A,B,C){
 return [C3(l),(B-A)/2,l*A-B,j*A-C,(B+(1-2*l)*A+j*l*(l-1))/2,2*C-(j+1)*A,l*C2(j)-C+A,C3(j)];
}
function gcd(a,b){while(b){const z=a%b;a=b;b=z;}return a;}
function slopes(j,l){
 const d=new Map([["0/1",[0,1]]]);
 for(let i=1;i<j;i++)for(let k=1;k<l;k++){
  const g=gcd(i,k),a=k/g,b=i/g;d.set(a+"/"+b,[a,b]);
 }
 const t=[...d.values()].sort((x,y)=>x[0]*y[1]-y[0]*x[1]),out=[];
 for(let i=1;i<t.length;i++)out.push([t[i-1][0]+t[i][0],t[i-1][1]+t[i][1]]);
 const tail=t.at(-1);out.push([tail[0]+tail[1],tail[1]]);return out;
}
function hullRows(n,onrow){
 let ctr={slopes:0,cells:0,distinct:0};
 for(let j=0;j<=Math.floor(n/2);j++){
  const l=n-j,seen=new Set();
  const emit=(A,B,C)=>{
   ctr.cells++;
   const k=A+"/"+B+"/"+C;if(seen.has(k))return;seen.add(k);ctr.distinct++;
   onrow(momentCounts(j,l,A,B,C));
  };
  if(j===0){emit(0,0,0);continue}
  for(let u=0;u<=l;u++)emit(j*u,j*u*u,(j*(j+1)/2)*u); // constants
  for(let k=0;k<=j;k++){const z=j-k;emit(z*l,z*l*l,(j*(j+1)/2-k*(k+1)/2)*l);} // jumps at i=k+1
  for(const [a,b] of slopes(j,l)){
   ctr.slopes++;const h=[];
   for(let i=1;i<=j;i++)for(let k=0;k<l;k++)h.push([(2*k+1)*b-2*i*a,i,k]);
   h.sort((x,y)=>x[0]-y[0]);
   let A=0,B=0,C=0;emit(A,B,C);
   for(let k=0;k<h.length;k++){
    if(k&&h[k-1][0]===h[k][0])throw Error("nongeneric slope");
    const [_,i,z]=h[k];A++;B+=2*z+1;C+=i;emit(A,B,C);
   }
  }
 }
 return ctr;
}
function quickHullCert(n){
 const N=C3(n),[ra,rb,lengths]=runWitness(n),LN=log2Bounds(N);
 const SA=mixed(ra),SB=mixed(rb),MB=rb[2]+rb[5];
 const cache=[null], es=[[0n,0n]], factors=[[],[]];
 for(let i=1;i<=N;i++){
  const x=log2Bounds(i);cache[i]=x;
  es[i]=[BigInt(i)*x[0],BigInt(i)*x[1]];
 }
 function h(r){
  let a=BigInt(N)*LN[0],b=BigInt(N)*LN[1];
  for(const v of r){a-=es[v][1];b-=es[v][0];}
  return [a,b]
 }
 function f(n){
  if(factors[n]!==undefined)return factors[n];
  const r=[];let x=n;
  for(let i=2;i*i<=x;i++){
   let e=0;while(x%i===0){e++;x/=i;}
   if(e)r.push([i,e]);
  }
  if(x>1)r.push([x,1]);
  return factors[n]=r;
 }
 const ha=h(ra),hb=h(rb);
 function decide(rows, coeffs, const2=0){
  let lo=BigInt(const2)*F,hi=lo;
  for(let i=0;i<rows.length;i++){
   const a=BigInt(coeffs[i]);
   lo+=a*rows[i][1][+(a<0)];hi+=a*rows[i][1][+(a>0)];
  }
  if(lo>0n)return 1;if(hi<0n)return -1;
  const u=new Map([[2,BigInt(const2)]]);
  for(let i=0;i<rows.length;i++){
   const a=BigInt(coeffs[i]),r=rows[i][0];
   for(const [p,e] of f(N))u.set(p,(u.get(p)||0n)+a*BigInt(e*N));
   for(const v of r)for(const [p,e] of f(v))u.set(p,(u.get(p)||0n)-a*BigInt(e*v));
  }
  if([...u.values()].some(e=>e!==0n))throw Error("interval overlap at nonzero vector");
  return 0;
 }
 if(decide([[ra,ha]],[1],-SA)<0||decide([[ra,ha],[rb,hb]],[-SB,SA],-SA*MB)<0)
  throw Error("R or L < 1");
 if(3*MB<SB)throw Error("side witness hypot");
 const X=N*(SA-SB)+MB*(N-SA);
 if(4*SA*MB-4*MB*(N-SA)-Math.max(0,X)<=0)throw Error("nonpositive constant prior");
 let ties=0,checked=0;
 const stats=hullRows(n,r=>{
  if(r.some(x=>!Number.isSafeInteger(x)||x<0)||r.reduce((a,b)=>a+b)!==N)throw Error("invalid row");
  const S=mixed(r),M=r[2]+r[5];
  const k=decide([[r,h(r)],[ra,ha],[rb,hb]],[SA*MB,M*SB-MB*S,-M*SA]);
  if(k<0)throw Error("exact negative "+n+" "+r);
  if(k===0)ties++;
  checked++;
 });
 return {n,checked,ties,...stats};
}

function runWitness(n){
 const j=Math.floor(n/2);
 let x=Math.floor(n/3),y=Math.floor((n+1)/3),z=n-x-y;
 if(n===4){x=z=1;y=2}
 if(n===5){x=z=1;y=3}
 const a=momentCounts(j,n-j,0,0,0);
 const b=momentCounts(y,n-y,x*y,x*x*y,x*y*(y+1)/2);
 return [a,b,[x,y,z]];
}

function directRows(w){
 const p=Array(8).fill(0);
 for(let i=0;i<w.length;i++)for(let j=i+1;j<w.length;j++)for(let k=j+1;k<w.length;k++)
  p[4*w[i]+2*w[j]+w[k]]++;
 return p;
}
function fullSupportCrossCheck(){
 const ctr=[0,0];let seed=5071;
 const contrasts=[];
 for(let i=0;i<8;i++)for(let sign of [-1,1])contrasts.push(Array.from({length:8},(_,j)=>sign*+(i===j)));
 for(let k=0;k<16;k++)contrasts.push(Array.from({length:8},()=>{seed=(101*seed+18013)%32749;return (seed%19)-9}));
 for(let n=4;n<=9;n++){
  const A=Array(32).fill(-Infinity),B=A.slice();
  function calc(p,r){return p.map((x,k)=>Math.max(x,contrasts[k].reduce((a,v,i)=>a+v*r[i],0)));}
  let v=A;
  const visit=(w,j)=>{
   if(w.length===n){v=calc(v,directRows(w));ctr[0]++;return;}
   visit([...w,0],j);
   if(j<n/2&&j+1<=Math.floor(n/2))visit([...w,1],j+1);
  };
  visit([],0);
  let u=B;hullRows(n,r=>{u=calc(u,r);});
  if(String(u)!==String(v))throw Error("linear-support controlled mismatch");
  ctr[1]+=32;
 }
 return ctr;
}
for(let n=4;n<=35;n++){
 const [a,b,[x,y,z]]=runWitness(n),h=Math.floor(n/2);
 const ra=directRows([...Array(h).fill(1),...Array(n-h).fill(0)]);
 const rb=directRows([...Array(x).fill(0),...Array(y).fill(1),...Array(z).fill(0)]);
 if(String(a)!==String(ra)||String(b)!==String(rb))throw Error("run witness differs from literal triple enumeration");
}
const ctr=fullSupportCrossCheck();
if(ctr[1]!==192)throw Error("control coverage");
const out=Array.from({length:32},(_,i)=>quickHullCert(i+4));
const totals=out.reduce((a,b)=>[a[0]+b.checked,a[1]+b.cells,a[2]+b.slopes,a[3]+b.ties],[0,0,0,0]);
if(String(totals)!=="875254,3230330,18483,149"||out[29].n!==33||out[29].checked!==99590)
 throw Error("replay coverage");
console.log(JSON.stringify({ctrl:ctr,totals,rows:out}));
