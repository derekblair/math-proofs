'use strict';
const assert=require('node:assert/strict'),abs=x=>x<0n?-x:x;
let seed=932651;function rand(k){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%k;}
function* subsets(v,k,i=0,p=[]){if(!k){yield p;return;}for(let j=i;j<=v.length-k;j++)yield* subsets(v,k-1,j+1,[...p,v[j]]);}
function det(a){
 a=a.map(x=>x.slice());const n=a.length;
 if(n===0)return 1n;
 let sign=1n,old=1n;
 for(let k=0;k<n-1;k++){
  let i=k;while(i<n&&a[i][k]===0n)i++;
  if(i===n)return 0n;
  if(i!==k){[a[i],a[k]]=[a[k],a[i]];sign=-sign;}
  const p=a[k][k];
  for(i=k+1;i<n;i++)for(let j=k+1;j<n;j++)a[i][j]=(a[i][j]*p-a[i][k]*a[k][j])/old;
  old=p;
 }
 return sign*a[n-1][n-1];
}
function solve(a,b){let d=det(a);if(!d)return null;
 const f=a[0].map((_,j)=>det(a.map((r,i)=>r.map((v,k)=>k===j?b[i]:v))));
 return d<0n?[f.map(x=>-x),-d]:[f,d];}
const compare=(a,b)=>a[0]*b[1]-b[0]*a[1];
const dot=(v,w)=>v.reduce((s,x,i)=>s+x*w[i],0n);
const hist={C:0,intersections:0,moments:0,LPs:0,bases:0,dual:0,pointTests:0,nontrivial:0,collapsed:0};
function dominance(xs,ys,t){
 const input=[...xs.map(v=>({v,side:0})),...ys.map(v=>({v,side:1}))];
 function rec(a,k){
  if(a.length<2)return 0n;
  if(k===t){const p=a.filter(x=>!x.side).length;return BigInt(p)*BigInt(a.length-p);}
  const z=a.slice().sort((x,y)=>(x.v[k]<y.v[k]?-1:x.v[k]>y.v[k]?1:x.side-y.side)),h=z.length>>1;
  const l=z.slice(0,h),r=z.slice(h);
  return rec(l,k)+rec(r,k)+rec([...l.filter(x=>!x.side),...r.filter(x=>x.side)],k+1);
 }
 return rec(input,0);
}
function moments(n,a,w,b,off,d){
 const masks=n=>Array.from({length:1<<n},(_,i)=>i),h=n>>1;
 const score=(mask,lo,hi,row)=>{let z=0n;for(let i=lo;i<hi;i++)if(mask>>(i-lo)&1)z+=row[i];return z;};
 const l=masks(h).map(x=>a.map(r=>-score(x,0,h,r))),r=masks(n-h).map(y=>a.map((row,j)=>score(y,h,n,row)-b[j]));
 const M=Array.from({length:d+1},(_,j)=>BigInt(1<<n)*off**BigInt(j));
 let f=1n;const fac=M.map((_,j)=>j===0?1n:f*=BigInt(j));
 for(let k=1;k<=Math.min(w.length,d);k++)for(const S of subsets(w.map((_,j)=>j),k)){
  const c=dominance(l.map(x=>S.map(j=>x[j])),r.map(x=>S.map(j=>x[j])),k),literal=l.reduce((s,x)=>s+r.filter(y=>S.every(j=>x[j]<=y[j])).length,0);
  assert.equal(c,BigInt(literal));hist.intersections++;
  let p=fac.map((_,j)=>off**BigInt(j));
  for(const j of S)p=fac.map((_,i)=>p.slice(0,i).reduce((s,x,h)=>s+x*w[j]**BigInt(i-h)*fac[i]/(fac[h]*fac[i-h]),0n));
  for(let j=k;j<=d;j++)M[j]+=c*p[j];
 }
 const vals=masks(n).map(x=>off+a.reduce((s,row,j)=>s+(score(x,0,n,row)>=b[j]?w[j]:0n),0n));
 for(let j=0;j<=d;j++){assert.equal(M[j],vals.reduce((s,x)=>s+x**BigInt(j),0n));hist.moments++;}
 return [M,vals];
}
function test(grid,M,T,actual){
 const d=M.length-1,F=grid.map(x=>Array.from({length:d+1},(_,j)=>x**BigInt(j))),H=grid.map(x=>x>=T?1n:0n);
 let lo=null,hi=null,pl=null,ph=null;
 for(const B of subsets(F.map((x,i)=>i),d+1)){
  hist.bases++;
  const rows=B.map(i=>F[i]),y=B.map(i=>H[i]),p=solve(rows,y),q=solve(M.map((_,j)=>rows.map(r=>r[j])),M);
  if(q&&q[0].every(x=>x>=0n)){
   const z=[dot(q[0],y),q[1]];
   if(!pl||compare(z,pl)<0n)pl=z;if(!ph||compare(z,ph)>0n)ph=z;
  }
  if(!p)continue;
  let upper=true,lower=true;
  for(let i=0;i<F.length;i++){const e=dot(p[0],F[i])-p[1]*H[i];if(e>0n)lower=false;if(e<0n)upper=false;hist.pointTests++;}
  const z=[dot(p[0],M),p[1]];hist.dual++;
  if(lower&&(!lo||compare(z,lo)>0n))lo=z;
  if(upper&&(!hi||compare(z,hi)<0n))hi=z;
 }
 assert.equal(compare(lo,pl),0n);assert.equal(compare(hi,ph),0n);
 assert.ok(compare(lo,[actual,1n])<=0n);assert.ok(compare(hi,[actual,1n])>=0n);
 if(compare(lo,hi)===0n)hist.collapsed++;else hist.nontrivial++;hist.LPs++;
}
for(let t=0;t<185;t++){
 const n=3+rand(5),m=2+rand(6),a=Array.from({length:m},()=>Array.from({length:n},()=>BigInt(rand(11)-5)));
 const w=a.map(()=>BigInt(rand(5)-2)),b=a.map(()=>BigInt(rand(9)-4)),off=BigInt(rand(5)-2),d=1+rand(4);
 const [M,vals]=moments(n,a,w,b,off,d);hist.C++;
 const low=w.reduce((s,x)=>s+(x<0n?x:0n),off),high=w.reduce((s,x)=>s+(x>0n?x:0n),off);
 const grid=[];for(let x=low;x<=high;x++)grid.push(x);
 if(grid.length<d+1)continue;
 for(let j=0;j<3;j++){const T=grid[rand(grid.length)];test(grid,M,T,BigInt(vals.filter(x=>x>=T).length));}
}
test([-1n,0n],[2n,-1n],0n,1n);
const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
function R(a,b=1n){const g=gcd(a,b);return b<0n?[-a/g,-b/g]:[a/g,b/g];}
const plus=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],div=(a,b)=>R(a[0]*b[1],a[1]*b[0]),pow=(a,k)=>[a[0]**BigInt(k),a[1]**BigInt(k)];
const zero=R(0n),one=R(1n);
function polyKernel(k){
 let p=[1n],q=[0n,1n];
 for(let i=2;i<=k;i++){const t=Array.from({length:i+1},(_,j)=>2n*(q[j-1]??0n)-(p[j]??0n));p=q;q=t;}
 const h=q.slice(1),K=Array.from({length:2*h.length-1},()=>0n);
 for(let i=0;i<h.length;i++)for(let j=0;j<h.length;j++)K[i+j]+=h[i]*h[j];
 const v=[zero,...K.map((x,i)=>R(x,BigInt(i+1)))];
 const I=x=>v.reduceRight((p,y)=>plus(mul(p,x),y),zero),a=I(one);
 return x=>div(plus(I(x),a),plus(a,a));
}
function amp(x){let p=zero;for(let j=4;j<=7;j++)p=plus(p,mul(R([35n,21n,7n,1n][j-4]),mul(pow(x,j),pow(plus(one,neg(x)),7-j))));return p;}
let margin=0;
for(const g of [R(1n,2n),R(2n,3n),R(1n)]){
 let k=1;while(BigInt(k)*g[0]<32n*g[1])k+=2;
 const q=polyKernel(k),half=div(g,R(2n)),eps=amp(R(1n,4n));
 let last=zero;
 for(let i=-24;i<=24;i++){
  const x=R(BigInt(i),24n),p=q(x);
  assert.ok(compare(p,last)>=0n&&compare(p,one)<=0n);last=p;
  const up=plus(amp(q(div(plus(x,half),plus(one,half)))),eps);
  const low=plus(amp(q(div(plus(x,neg(half)),plus(one,half)))),neg(eps));
  const step=i>=0?one:zero;
  assert.ok(compare(low,step)<=0n&&compare(step,up)<=0n);
  if(compare(i<0?neg(x):x,g)>=0n)assert.ok(compare(plus(up,neg(low)),mul(R(3n),eps))<=0n);
  margin++;
 }
}
console.log(JSON.stringify({...hist,margin}));
