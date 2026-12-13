"use strict";
const D=65536n;
function lb(h,e){let lo=D,hi=2n*D;while(hi-lo>1){const m=(lo+hi)>>1n;if(m**BigInt(e)<=D**BigInt(e)<<(3n*BigInt(h)))lo=m;else hi=m;}return lo;}
function f(x,y){return D**4n+x*D**3n+x*y*D**2n+x*x*y*D+x*x*y*y;}
let cores=[];
for(let p=0;p<=29;p++)for(let q=0;q<=25;q++)for(let e=0;e<=75;e++)if(Math.max(2*p,2*q,p+q+21)<=e&&e<=Math.min(3*p,3*q)){
 const x=lb(e-2*p,e),y=lb(e-2*q,e);if(BigInt(q)*D**4n>=f(x,y)&&BigInt(p)*D**4n>=f(y,x))cores.push([p,q,e]);}


const expected=[[25,25,71],[26,24,71],[26,25,72],[26,25,73],[27,24,72],[27,25,73],[27,25,74],[28,25,74],[28,25,75],[29,25,75]];
if(JSON.stringify(cores)!==JSON.stringify(expected))throw cores;
const moments=cores.map(([p,q,e])=>{let h=e-2*p,s=3*q-e,S=e+3*h,W=Math.max(4*q+18*h-8*s,24*h-8*s);return [p,q,e,3*(S+W)-20*s,(q-1)*e];});
const remain=moments.filter(r=>r[3]<=r[4]).map(r=>r.slice(0,3));
if(JSON.stringify(remain)!=="[[26,25,72],[27,25,73],[28,25,74],[28,25,75],[29,25,75]]")throw remain;
const ks=[];for(let a=0;a<=2;a++)for(let b=a;b<=2;b++)for(let c=b;c<=2;c++){let x=[a,b,c];const L=1836+x.reduce((s,k)=>s-4-26*k+3*k*k,0);if(L<=24*72)ks.push([x,L]);}
if(JSON.stringify(ks)!=="[[[1,2,2],1721],[[2,2,2],1704]]")throw ks;

function profile(q,sum,fn){const R=[];for(let a=0;a<=q;a++)for(let b=0;b<=q-a;b++)for(let c=0;c<=q-a-b;c++){const d=q-a-b-c;if(b+2*c+3*d===sum&&fn(a,b,c,d))R.push([a,b,c,d]);}return R;}
const typ=[];
for(let i=0;i<=2;i++)for(let j=i;j<=2;j++)for(let k=j;k<=2;k++)if(i+j+k>=1){let a=[i,j,k],r=[0,1,2].map(x=>a.filter(v=>v===x).length);typ.push({s:a.join(""),r,d:i+j+k,z:r[0]});}
function choose2(a){return a*(a-1)/2;}
function extremes(n,m){if(!n){if(m)throw m;return [0,0];}let a=Math.floor(m/n),b=m%n;return [(n-b)*choose2(a)+b*choose2(a+1),3*Math.floor(m/3)+choose2(m%3)];}
function pairbounds(A){A=A.slice().sort((a,b)=>a-b);let lo=0,hi=0;for(let j=0;j<A.length/2;j++)lo+=A[j]*A[A.length-j-1];for(let j=0;j<A.length;j+=2)hi+=A[j]*A[j+1];return [lo,hi];}
const ep=[];for(let a=0;a<3;a++)for(let b=a;b<3;b++){const r=[0,1,2].map(x=>Number(a===x)+Number(b===x));ep.push({s:""+a+b,r,d:a+b,z:r[0]});}
function classify(pure){
 const out=[];
 for(let k of pure?[0]:[1,2]){
  const q=pure?25:24,sum=pure?24:18+k,n=pure?17:18-k;
  const eps=pure?[[]]:k===1?ep.map(x=>[{...x,d:x.d+1}]):ep.flatMap((x,i)=>ep.slice(i).map(y=>[x,y]));
  for(const p of profile(q,sum,(a,b,c,d)=>pure?3*c+12*d<=28:3*c+12*d<=(k===1?10:16))){
   let any=0,mom=0,ways=0,W=null;
   for(const U of eps){
    const r=[3*p[0],2*p[1],p[2]].map((x,j)=>x-U.reduce((s,u)=>s+u.r[j],0));
    if(r.some(v=>v<0))continue;
    const xs=[];
    function rec(i,left,b){
     if(i===typ.length){
      if(left||b.some(Boolean))return;
      any++;
      if(!pure){
       const R=(k===1?7:8)-U.reduce((s,u)=>s+u.d,0);
       if(xs[0]>R)return;
      }
      const all=[...U.map(x=>({...x,ct:1,on:1})),...typ.map((x,j)=>({...x,ct:xs[j],on:0})).filter(x=>x.ct)];
      const slack=all.reduce((a,x)=>a+x.ct*x.z*(x.d-(x.on?0:2)),0);
      if(slack<0)return;
      mom++;
      const F2=all.reduce((a,x)=>a+x.ct*choose2(x.z),0), Z2=all.reduce((a,x)=>a+(x.z===2?2*x.ct:0),0);
      const [min0,max0]=extremes(p[0],Z2), vals=all.flatMap(x=>Array(x.ct*x.r[1]).fill(x.z)),[min1,max1]=pairbounds(vals);
      const D=k===2?U[0].z*U[1].z:0;
      const possibleMin=F2+min0+min1+D,possibleMax=F2+max0+max1+D;
      const P=choose2(p[0]);
      if(possibleMin>P||possibleMax<P-Math.floor(slack/2))return;
      ways++;
      if(!W)W=[U.map(u=>u.s),xs.slice(),slack,possibleMin,possibleMax];
      return;
     }
     const {r}=typ[i];for(let c=0;c<=left;c++){const v=b.map((d,j)=>d-c*r[j]);if(v.some(x=>x<0))break;xs.push(c);rec(i+1,left-c,v);xs.pop();}
    }
    rec(0,n,r);
   }
   out.push({k,p,any,mom,ways,W});
  }
 }
 return out;
}

let last=[];
for(let m=0;m<81;m++){let raw=m,U=[];for(let j=0;j<4;j++){U.push(raw%3);raw=Math.floor(raw/3);}
 const d=U.reduce((a,b)=>a+b,0),za=U.map(x=>2-x);
 const D=za[0]*za[1]+za[2]*za[3],Z=U.filter(x=>x===1).length;
 for(let E=0;E<=15;E++){
  let M1=E+d-2, n2=15-E-M1;
  if(M1<0||n2<0||2*M1>Z)continue;
  const slack=Z-2*M1,F2=za.reduce((a,b)=>a+choose2(b),0)+M1;
  const vals=[...U.flatMap((d,i)=>Array(d).fill(za[i])),...Array(M1).fill(2),...Array(2*n2).fill(1),...Array(3*E).fill(0)];
  if(vals.length!==32)throw vals;
  const [mi,ma]=pairbounds(vals),[jlo,jhi]=extremes(7,2*F2);
  if(F2+D+mi+jlo>21||F2+D+ma+jhi<21-Math.floor(slack/2))continue;
  last.push({U:[...U].sort(),E,M1,D,slack});
 }
}
const twoD=[...new Set(last.map(JSON.stringify))].map(JSON.parse);

if(twoD.length!==3||twoD.some(x=>x.slack))throw twoD;
const pure=classify(true),pruned=classify(false);
const totals=[pure,pruned].map(B=>B.reduce((a,x)=>[a[0]+x.any,a[1]+x.mom,a[2]+x.ways],[0,0,0]));
if(JSON.stringify(totals)!=="[[2460,166,138],[5495,173,129]]")throw totals;
console.log(JSON.stringify({cores,moments,ks,twoD,pure:pure.filter(x=>x.ways),pruned:pruned.filter(x=>x.ways),totals}));
