'use strict';
// Exact bounded-degree orientation and Gold fixtures; node >= 18.
const assert=require('node:assert/strict');
const choose=(a,b)=>{let v=1;for(let j=1;j<=b;j++)v=v*(a-j+1)/j;return v};
let posets=0, oriented=0, sharp=0, cycles=0, nearHalf=0;
for(let n=2;n<=6;n++){
 const e=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)e.push([i,j]);
 for(let mask=0;mask<2**e.length;mask++){
 const p=Array(n).fill(0), s=Array(n).fill(0), d=Array(n).fill(n-1);
 e.forEach(([i,j],k)=>{if(mask>>k&1){p[j]|=1<<i;s[i]|=1<<j;d[i]--;d[j]--;}});
 if(e.some(([i,j])=>(p[j]>>i&1)&&((s[j]&s[i])!==s[j])))continue;
 posets++;
 const L=[]; function rec(m,l){if(l.length===n){L.push(l);return;}
 for(let i=0;i<n;i++)if(!(m>>i&1)&&!(p[i]&~m))rec(m|1<<i,l.concat(i));}rec(0,[]);
 const count=(i,j)=>(L.filter(l=>l.indexOf(i)<l.indexOf(j))).length;
 const N=L.length,D=Math.max(...d),q=choose(2*D,D);
 for(const [u,v] of e)if(!(p[v]>>u&1))for(const [x,y] of [[u,v],[v,u]]){
  let R=0;const images=new Map();const C=choose(d[x]+d[y],d[x]);
  for(const l of L){const i=l.indexOf(y),j=l.indexOf(x);if(j<i){R++;continue;}
   const mid=l.slice(i,j+1),A=mid.filter(a=>a===x||(p[x]>>a&1)),B=mid.filter(b=>!A.includes(b));
   assert(A.length<=d[y]&&B.length<=d[x]&&A.at(-1)===x&&B[0]===y);
   const out=[...l.slice(0,i),...A,...B,...l.slice(j+1)];
   assert(e.every(([a,b])=>!(p[b]>>a&1)||out.indexOf(a)<out.indexOf(b)));
   const key=out.join(',');images.set(key,(images.get(key)||0)+1);
  }
  for(const m of images.values())assert(m<C);
  assert(R*C>=N);oriented++;if(R*C===N)sharp++;
  if(R>=2 && R*2>=N && 8*q*R<=(4*q+1)*N){
   nearHalf++;
   for(const [a,b] of e){
    const inner=L.filter(l=>l.indexOf(x)<l.indexOf(y));
    const t=inner.filter(l=>l.indexOf(a)<l.indexOf(b)).length;
    if(t&&t<R)assert(4*q*(R+Math.max(t,R-t))<=(4*q-1)*N);
   }
  }
 }
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)for(let z=0;z<n;z++)if(new Set([x,y,z]).size===3){
  const a=N-count(x,y),b=N-count(y,z),c=N-count(z,x);
  if(2*a>=N||2*b>=N||2*c>=N||a<b||a<c)continue;
  const cells=[0,0,0,0];
  for(const l of L)cells[(l.indexOf(x)<l.indexOf(y)?2:0)+(l.indexOf(y)<l.indexOf(z)?1:0)]++;
  const v=Math.max(cells[0]+cells[1]+Math.max(cells[0],cells[1]),cells[2]+cells[3]+Math.max(cells[2],cells[3]));
  assert(q*q*v<=(q*q-1)*N);cycles++;
 }
}
}
const F=[0n,1n];for(let i=2;i<=140;i++)F.push(F[i-1]+F[i-2]);
for(let n=3;n<=128;n++){
 const T=F[n+1];
 for(let i=1;i<n;i++){
  const x=F[i]*F[n-i];assert(2n*x<=T);
  if(i>1&&i<n-1)assert(13n*x<=4n*T && 3n*(T-x)>2n*T);
  else assert(T-x===F[n]&&T===F[n]+F[n-1]);
 }
}
for(let dx=1;dx<=20;dx++)for(let dy=1;dy<=20;dy++){
 let s=0n; const cb=(a,b)=>{let v=1n;for(let i=1;i<=b;i++)v=v*BigInt(a-i+1)/BigInt(i);return v};
 for(let a=1;a<=dy;a++)for(let b=1;b<=dx;b++)s+=cb(a+b-2,a-1);
 assert(s+1n===cb(dx+dy,dx));
}
console.log({posets,oriented,sharp,cycles,nearHalf,pathSizes:[3,128],hockeyStickCap:20});

const pred=[0,0,0,4,1,2,9,18,36], cycleTypes={};
function cycleRec(m,l){
 if(l.length===9){const k=l.filter(x=>x>=3&&x<=5).join('');cycleTypes[k]=(cycleTypes[k]||0)+1;return;}
 for(let x=0;x<9;x++)if(!(m>>x&1)&&!(pred[x]&~m))cycleRec(m|1<<x,l.concat(x));
}
cycleRec(0,[]);
for(const k of ['345','453','534'])assert(cycleTypes[k]===243);
for(const k of ['354','435','543'])assert(cycleTypes[k]===234);
assert(3*243+3*234===1431 && 3*243+234===963);
const N9=1431,P9=720,W9=477,q9=choose(12,6);
assert(q9*q9*(P9+W9)<=(q9*q9-1)*N9);
console.log({cycleTypes,N9,P9,W9,WorstGoldNumerator:P9+W9});
