"use strict";
const D=65536n;
function lb(h,e){let lo=D,hi=2n*D;while(hi-lo>1){const m=(lo+hi)>>1n;if(m**BigInt(e)<=D**BigInt(e)<<(3n*BigInt(h)))lo=m;else hi=m;}return lo;}
function f(x,y){return D**4n+x*D**3n+x*y*D**2n+x*x*y*D+x*x*y*y;}
let cores=[];
for(let p=0;p<=28;p++)for(let q=0;q<=24;q++)for(let e=0;e<=72;e++)if(Math.max(2*p,2*q,p+q+20)<=e&&e<=Math.min(3*p,3*q)){
 const x=lb(e-2*p,e),y=lb(e-2*q,e);if(BigInt(q)*D**4n>=f(x,y)&&BigInt(p)*D**4n>=f(y,x))cores.push([p,q,e]);}

const expected=[[25,24,69],[26,23,69],[26,24,70],[26,24,71],[27,24,71],[27,24,72],[28,24,72]];
if(JSON.stringify(cores)!==JSON.stringify(expected))throw cores;
const moments=cores.map(([p,q,e])=>{const h=e-2*p,s=3*q-e,S=e+3*h,W=Math.max(4*q+18*h-8*s,24*h-8*s),L=3*(S+W)-20*s;return [p,q,e,L,(q-1)*e];});
const remaining=moments.filter(r=>r[3]<=r[4]).map(r=>r.slice(0,3));
if(JSON.stringify(remaining)!=="[[26,24,70],[27,24,71],[28,24,72]]")throw moments;
const kd=[];
for(let a=0;a<=2;a++)for(let b=a;b<=2;b++){
 const L=1668+[a,b].reduce((z,k)=>z-4-26*k+3*k*k,0);
 if(L<=23*70)kd.push([a,b,L]);
}
if(JSON.stringify(kd)!=="[[1,2,1597],[2,2,1580]]")throw kd;
const shared=3*(18-3)-10;
if(shared<=32)throw shared;
const s2=[];
for(let c2=0;c2<=3;c2++)for(let c3=0;c3<=1;c3++)for(let d=0;d<=3;d++)if(c2+3*c3+d<=3){let c0=6+c2+2*c3;if(c0<=c2+d)s2.push([c0,c2,c3,d]);}
if(s2.length)throw s2;
const s1=[];
for(let k=0;k<=2;k++){
 let maxOn=0;
 if(k){let v=0;for(let a=0;a<=2;a++)for(let b=a;b<=2;b++){
  const z=(a===0?1:0)+(b===0?1:0),d=a+b+2-k,spent=(a===2?1:0)+(b===2?1:0);
  v=Math.max(v,z*d-spent);
 }maxOn=k*v;}
 s1.push([k,maxOn,5-k]);
}
if(s1.some(r=>r[1]>=r[2]))throw s1;
const pure=[];
for(let t=0;t<=Math.floor(16/3);t++)if(t*(6-t)<=3*(16-3*t))pure.push([t,24-2*t,t,16-3*t]);
if(JSON.stringify(pure)!=="[[0,24,0,16],[1,22,1,13],[2,20,2,10],[3,18,3,7],[4,16,4,4]]")throw pure;
if(2*19<=2*18)throw Error("extra line");
console.log(JSON.stringify({cores,moments,kd,shared,s2,s1,pure}));
