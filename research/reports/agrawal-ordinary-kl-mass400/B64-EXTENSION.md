# Ordinary binomial KL at minority mean at least 64

Written proof and independent exact arithmetic, not Lean-verified or independently reviewed as an analytic proof. This extends the [B96 result](B96-EXTENSION.md) by treating the finite minority-mean band 64≤B≤96. Definitions, symmetry p≤1/2, signed dependency and integration follow the preceding drafts. The proposed derivative cap is the same 2 log 2, with matching MGF excess coefficient. The signed 2/e dependency still has a Lean gap at n=385–1023. No result for all binomial parameters or novelty claim.

Let τ=aB. For τ≥84 use the B96 high-tilt analytic proof. On τ∈[0,84], use the original outward and reflected inward continuum bounds, with a widened paired interval τ∈[1,8]. There the exact cap is 1.3862<2 log 2, by the first four terms in 2 atanh(1/3). Outside that interval, the sum of outward .65053 and signed inward 2/e applies. The central band p≥3/8 is handled directly at finite n, rather than by upper-bounding its lattice with a continuum.

## Finite direct sector, p≥3/8, τ∈[1,8]

Because B=np∈[64,96], p≤1/2, and p≥3/8, the sample size must be an integer n∈[128,256]. For each such integer, take p∈[max(3/8,64/n),min(1/2,96/n)], rounding endpoints outward onto the probability grid. The fitted mass of count k is exactly binom(n,k) k^k (n−k)^(n−k)/n^n, with 0^0=1. This sector bounds the whole derivative 2 sqrt(τ/B) sum_k m_k h(τ D(k/n||p)/p); no loss from the continuum approximation.

For fixed q=k/n, D(q||p)/p decreases up to p=q and increases after p=q. Before q, D decreases while p increases. After q, its derivative times p² equals (p−q)/(1−p)−D, which is nonnegative by D=∫_q^p (x−q)/(x(1−x)) dx ≤ (p−q)/(1−p). Use zero as the lower bound if the box crosses p=q, and the maximum at the two endpoints as the upper bound. Directed log intervals bound each endpoint value. Bound the h factor by an interval maximum, the prefactor by B≥max(64,n p_L), and the fitted weights by ceilings of exact integer ratios. All 129 sample-size roots and 7,174 direct leaves passed independent exact arithmetic; the verifier forms binomial coefficients by factorials, not the generator's recurrence.

## Angular companion and small probability sector

The companion tree uses the B96 geometric inequalities and ordinary proof normalization, except for the widened paired band above. The one marker leaf is explicitly checked to lie inside p≥3/8 and τ∈[1,8], so the 129 exact-count roots cover it under 64≤B≤96. The other 1,224 leaves are verified by two independent rounding implementations. Their summed area plus that marker's area equals the entire p,τ compact rectangle.

For p≤1/16 and τ∈[1,8], the normalized inward continuum over t∈[1,3] has cap .560 (15 interval leaves). Its additional mesh and first atom bounds stay 1.70/B and 26/B³ as in B96. Here is the tail bound for the newly added τ near 1. With t>3 and v=k/B>9, Poisson gives z=τ D(k/n||p)/p≥1+1.19v≥11.71 because log9>2.19 (first three terms of 4 atanh(1/2)). Hence h(z)≤exp(−.75z) by exp(2.9)>12. When q=k/n≤1/2, the geometric sum combined with fitted Stirling prefactor <1.07/B gives <2.4 exp(−8.78)<.0004. When q≥1/2 and p≥1/32, the prefactor for all fitted counts is ≤68, so that remainder is ≤68·11.71 exp(−11.71)<.00664. When p≤1/32, the Poisson rate also gives z≥.85/p (log16>2.7); the product (4+4sqrt(8/p)) exp(−.6375/p) decreases in 1/p≥32 and is <68 exp(−20.4)<.000068. These exponential bounds follow from positive Taylor sums. The middle and far contributions are under .008 in total, making the small-p paired upper .568+1.70/B+26/B³.

## Reproduction

Save the code block below as `replay-b64.cjs` and run it with Node. Its three independent checks cover 7,174 exact-count leaves, 1,224 angular leaves, and 15 small-p continuum leaves. The angular marker is recorded separately and discharged by the finite exact-count sector, not counted as an arithmetic leaf. Independence refers to arithmetic implementations and geometric cover checking, not independent review of the mathematical reduction.

```javascript
"use strict";
const directGen=(mass,N,Q=256,depth=20,target=650)=>{
const T=1n<<48n,S=1n<<18n,AD=1n<<17n,ONE=1n<<35n,U=1n<<25n,bb=BigInt(mass),q=BigInt(Q),nn=BigInt(N),D=nn*nn;
const C=(a,b)=>-((-a-(a>=0n?b-1n:0n))/b);
const ceil=(a,b)=>a>=0n?(a+b-1n)/b:a/b;
const rt=x=>{if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}};
const root=(x,y)=>rt(S*S*x/y)+1n;
const L2=195103586505159n;
const anchor=[0n,62809325909297n,114128281861724n,157517840876031n];
const logMemo=new Map();
function log(P,Q){
 if(Q===0n)return[0n,0n];
 const key=P+':'+Q;let h=logMemo.get(key);if(h)return h;
 let e=0n;while(P>2n*Q){Q*=2n;e++;}
 const a=P-Q,d=P+Q;
 if(a<0n||3n*a>d)throw Error('bad normalization');
 let x=a,y=d,b=a*a,c=d*d,z=e*L2;
 for(let i=0n;i<16n;i++){z+=(2n*T*x)/((2n*i+1n)*y);x*=b;y*=c;}
 h=[z,z+17n*(e+1n)];logMemo.set(key,h);return h;
}
const E=ceil(T*(2n*1024n**2n-2n*1024n+1n),2n*1024n**2n);
const exp=[T],tab=[0n];
for(let j=1;j<=32768;j++){const y=ceil(exp[Math.floor(j/2)]**2n,T);exp.push(j%2?ceil(y*E,T):y);tab.push(ceil(BigInt(j)*exp[j]*S,1024n*T));}
const expLower=[T], yLower=[0n];
for(let j=1;j<=32768;j++){
let y=expLower[Math.floor(j/2)]**2n/T;if(j%2)y=y*1023n/1024n;
expLower.push(y);yLower.push(BigInt(j)*y*S/(1024n*T));}
function minBand(l,h){
 if(h>32768n*U)return 0n;
 const a=yLower[Number(l/U)],b=yLower[Number(ceil(h,U))];
 return a<b?a:b;
}
const peak=ceil(1000n*S,2718n);
function tail(x){if(x<ONE)return peak;const j=x/U;return tab[Number(j<32768n?j:32768n)];}
function band(l,h){return l>=ONE?tail(l):h<=ONE?tab[Number(ceil(h,U))]:peak;}
const fact=new Map();
function direct(n,p0,p1,l,h) {
 const N=BigInt(n),P=BigInt(p0),Q=BigInt(p1),A=BigInt(l),H=BigInt(h);
 let records=fact.get(n); if(!records){
   let C=1n;
   const dn=N**N,arr=[];
   for(let k=0n;k<=N;k++){const m=N-k;
    const w=ceil(S*C*k**k*m**m,dn);
    arr.push([k,m,w,log(N,k),log(N,m)]);
    if(k<N)C=C*(N-k)/(k+1n);
   }
   records={arr,rows:new Map()};fact.set(n,records);
 }
 function rs(p){
 if(records.rows.has(p))return records.rows.get(p);
 const [xL,xH]=log(q,p),[yL,yH]=log(q,q-p);
 const divisor=N*p*(1n<<30n);
 const out=records.arr.map(([k,m,w,lk,lm])=>{
 const a=q*(k*(xL-lk[1])+m*(yL-lm[1]));
 const b=q*(k*(xH-lk[0])+m*(yH-lm[0]));
 return [a>0n?a/divisor:0n,ceil(b,divisor)]});
 records.rows.set(p,out);return out;
 }
 const ra=rs(P),rb=rs(Q);let total=0n;
 for(let k=0;k<=n;k++){
 const j=BigInt(k)*q, lo=j<P*N?ra[k][0]:j>Q*N?rb[k][0]:0n;
 const hi=ra[k][1]>rb[k][1]?ra[k][1]:rb[k][1];
 total+=records.arr[k][2]*band(A*lo,H*hi);
 }
 const mn=N*P>64n*q?N*P:64n*q;
 return 2n*root(H*q,AD*mn)*total;
}
const counter={leaves:0,nodes:0,fail:0,max:0n};let errors=[];
const directRoots=[];
for(let n=128;n<=256;n++){
  const lo=Math.max(3*Q/8,Math.floor(Q*64/n)),hi=Math.min(Q/2,Math.ceil(Q*96/n));
  if(lo>hi)continue;
  const D=S**3n;
  function rec(b,d){
    counter.nodes++;
    const [p0,p1,l,h]=b;
    const z=direct(n,p0,p1,l,h);
    if(100000n*z<=138620n*D){counter.leaves++;if(z>counter.max)counter.max=z;return [1];}
    if(d===0||counter.nodes>60000){counter.fail++;if(errors.length<8)errors.push([n,b,Number(z)/Number(D)]);return null;}
    const u=p1-p0,v=(h-l)/65536;let j=u/64>v?0:2;if(b[j]+1>=b[j+1])j=2-j;if(b[j]+1>=b[j+1]){counter.fail++;return null;}
    const cut=Math.floor((b[j]+b[j+1])/2),left=b.slice(),right=b.slice();left[j+1]=cut;right[j]=cut;
    return [j,cut,rec(left,d-1),rec(right,d-1)];
  }
  directRoots.push([n,[lo,hi,131072,8*131072],rec([lo,hi,131072,8*131072],26)]);
}
return {counter:{...counter,max:String(counter.max),den:String(S**3n)},errors,roots:counter.fail?null:directRoots};};
const directAudit=(cfg)=>{
const {N,Q,mass,target,tree}=cfg;const S=2n**18n,T=2n**48n,A=131072n,step=2n**25n,one=2n**35n,D=BigInt(N)**2n,M=BigInt(Q),B=BigInt(mass);
const up=(x,y)=> x>=0n?(x+y-1n)/y:x/y;
function sqrtCeilScaled(x,y){
  const a=S*S*x,q=a/y;if(q<2n)return q*q*y===a?q:q+1n;
  let h=2n**BigInt(Math.ceil(q.toString(2).length/2));while(1){const v=(h+q/h)/2n;if(v>=h)return h*h*y===a?h:h+1n;h=v;}
}
function reduce(a,b) {let x=a,y=b;while(y){[x,y]=[y,x%y]}return [a/x,b/x];}
function atanh(c,d) {
 // Downward fixed-point term rounding. Bound dropped ticks and remainder separately.
 if(!c)return [0n,0n];
 const z=c*c,w=d*d;
 let v=c,dv=d,s=0n;
 for(let k=1n;k<40n;k+=2n){s+=2n*T*v/(k*dv); v*=z;dv*=w;}
 // 20 truncation errors, and the geometric tail upper bound at c/d ≤ 1/3.
 return [s,s+20n+up(2n*T*v*w,41n*dv*(w-z))];
}
const ln2=atanh(1n,3n), logs=new Map();
function bracket(n,dnt) {
 if(!dnt)return [0n,0n];if(n===dnt)return[0n,0n];
 const key=n+","+dnt; if(logs.has(key))return logs.get(key);
 let d=dnt,k=0n;
 while(n>=2n*d){d*=2n;k++;}
 const [c,g]=reduce(n-d,n+d),[lo,hi]=atanh(c,g);
 const r=[lo+k*ln2[0],hi+k*ln2[1]];
 logs.set(key,r);return r;
}
let p=1024n;const ep=up(T*6n*p**3n,6n*p**3n+6n*p**2n+3n*p+1n), e=[T], fx=[0n];
for(let j=1;j<=32768;j++){const a=e[j>>1];const y=j%2?up(a*a*ep,T*T):up(a*a,T);e.push(y);fx.push(up(BigInt(j)*y*S,p*T));}
const em=(T*(6n*p**3n-6n*p**2n+3n*p-1n))/(6n*p**3n);
const expFloor=[T], lowFun=[0n];
for(let i=1;i<=32768;i++){
 const q=expFloor[i>>1];
 const val=i%2?q*q*em/(T*T):q*q/T;
 expFloor.push(val);lowFun.push(BigInt(i)*val*S/(p*T));
}
const low=(a,b)=>{
 const i=Number(a/step),j=Number(up(b,step));
 if(i<0||j>32768)return 0n;
 const f=lowFun[i],g=lowFun[j];return f<g?f:g;
};
const peak=up(1000n*S,2718n);
function tail(l){return l<one?peak:fx[Number(l/step>32768n?32768n:l/step)]}
function band(l,h){return h<=one?fx[Number(up(h,step))]:tail(l)}
const maxOrder=256,fs=[1n];for(let i=1;i<=maxOrder;i++)fs.push(fs[i-1]*BigInt(i));
const base=S**3n;let worst=0n,bad=0,leaves=0,roots=0;
let area=0n,diag=[];
for(const [n,box,tree] of cfg.roots) {
 if(n!==roots+128)throw Error("missing order");
 const nB=BigInt(n),q=M;
 const lo=Number(BigInt(3*Q/8)>64n*q/nB?BigInt(3*Q/8):64n*q/nB);
 const hi=Number(BigInt(Q/2)<up(96n*q,nB)?BigInt(Q/2):up(96n*q,nB));
 if(box.join()!==[lo,hi,131072,8*131072].join())throw Error("root mismatch");
 roots++;
 const weights=[],l1=[],l2=[],den=nB**nB;
 for(let k=0;k<=n;k++){
  const j=BigInt(k),m=nB-j,c=fs[n]/(fs[k]*fs[n-k]);
  weights.push(up(S*c*j**j*m**m,den));
  l1.push(bracket(nB,j));l2.push(bracket(nB,m));
 }
 const rows=new Map(),terms=(p)=>{
  if(rows.has(p))return rows.get(p);
  const x=BigInt(p),a=bracket(q,x),b=bracket(q,q-x),div=nB*x*(2n**30n);
  const order=weights.map((_,i)=>{
   const k=BigInt(i),h=nB-k;
   const l=q*(k*(a[0]-l1[i][1])+h*(b[0]-l2[i][1]));
   const u=q*(k*(a[1]-l1[i][0])+h*(b[1]-l2[i][0]));
   return [l>0n?l/div:0n,up(u,div)];
  });
  rows.set(p,order);return order;
 };
 const todo=[[box,tree]];
 while(todo.length){
  const [[p0,p1,a0,a1],t]=todo.pop();
  if(t.length===4){const[d,c,v,w]=t;if(d===0&&p0<c&&c<p1){todo.push([[p0,c,a0,a1],v],[[c,p1,a0,a1],w]);continue;}
   if(d===2&&a0<c&&c<a1){todo.push([[p0,p1,a0,c],v],[[p0,p1,c,a1],w]);continue;}throw Error("split");
  }
  if(t.length!==1||t[0]!==1)throw Error("leaf");
  const l=terms(p0),u=terms(p1),L=BigInt(a0),U=BigInt(a1);let sum=0n;
  for(let k=0;k<=n;k++){
   const empirical=BigInt(k)*q,pLo=BigInt(p0)*nB,pHi=BigInt(p1)*nB;
   const low=empirical<pLo?l[k][0]:empirical>pHi?u[k][0]:0n,high=l[k][1]>u[k][1]?l[k][1]:u[k][1];
   sum+=weights[k]*band(L*low,U*high);
  }
  const nx=nB*BigInt(p0),lower=nx>64n*q?nx:64n*q;
  const z=2n*sqrtCeilScaled(U*q,A*lower)*sum;
  if(100000n*z>138620n*base){bad++;if(diag.length<5)diag.push([n,p0,p1,a0,a1,String(z)]);}
  if(z>worst)worst=z;leaves++;area+=BigInt(p1-p0)*BigInt(a1-a0);
 }
}
if(roots!==129)throw Error("order count");
return {roots, leaves, bad, worst:String(worst),scale:String(base),tileArea:String(area),diag};
};
const angularGen=(mass,N,Q=256,depth=20,target=650)=>{
const T=1n<<48n,S=1n<<18n,AD=1n<<17n,ONE=1n<<35n,U=1n<<25n,bb=BigInt(mass),q=BigInt(Q),nn=BigInt(N),D=nn*nn;
const C=(a,b)=>-((-a-(a>=0n?b-1n:0n))/b);
const ceil=(a,b)=>a>=0n?(a+b-1n)/b:a/b;
const rt=x=>{if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}};
const root=(x,y)=>rt(S*S*x/y)+1n;
const L2=195103586505159n;
const anchor=[0n,62809325909297n,114128281861724n,157517840876031n];
const logMemo=new Map();
function log(P,Q){
 if(Q===0n)return[0n,0n];
 const key=P+':'+Q;let h=logMemo.get(key);if(h)return h;
 let e=0n;while(P>2n*Q){Q*=2n;e++;}
 const a=P-Q,d=P+Q;
 if(a<0n||3n*a>d)throw Error('bad normalization');
 let x=a,y=d,b=a*a,c=d*d,z=e*L2;
 for(let i=0n;i<16n;i++){z+=(2n*T*x)/((2n*i+1n)*y);x*=b;y*=c;}
 h=[z,z+17n*(e+1n)];logMemo.set(key,h);return h;
}
const E=ceil(T*(2n*1024n**2n-2n*1024n+1n),2n*1024n**2n);
const exp=[T],tab=[0n];
for(let j=1;j<=32768;j++){const y=ceil(exp[Math.floor(j/2)]**2n,T);exp.push(j%2?ceil(y*E,T):y);tab.push(ceil(BigInt(j)*exp[j]*S,1024n*T));}
const expLower=[T], yLower=[0n];
for(let j=1;j<=32768;j++){
let y=expLower[Math.floor(j/2)]**2n/T;if(j%2)y=y*1023n/1024n;
expLower.push(y);yLower.push(BigInt(j)*y*S/(1024n*T));}
function minBand(l,h){
 if(h>32768n*U)return 0n;
 const a=yLower[Number(l/U)],b=yLower[Number(ceil(h,U))];
 return a<b?a:b;
}
const peak=ceil(1000n*S,2718n);
function tail(x){if(x<ONE)return peak;const j=x/U;return tab[Number(j<32768n?j:32768n)];}
function band(l,h){return l>=ONE?tail(l):h<=ONE?tab[Number(ceil(h,U))]:peak;}
const rows=new Map();
function row(p){
 if(rows.has(p))return rows.get(p);
 const P=BigInt(p),n=q*D,den=P===0n?D:P*D,ds=den*(1n<<30n),j=[],lo=[],hi=[];
 const LA=log(q,P),LB=log(q,q-P);
 for(let k=0n;k<=nn;k++){
  const x=k*k, a=P*x,b=n-a;
  j.push(root(n,n-a));
  let l,h;
  if(P===0n){const [u,v]=log(D,x);l=(D-x)*T-x*v;h=(D-x)*T-x*u;}else{
   const [l1,u1]=log(n,a),[l2,u2]=log(n,b);
   l=a*(LA[0]-u1)+b*(LB[0]-u2);
   h=a*(LA[1]-l1)+b*(LB[1]-l2);
  }
  lo.push((l<0n?0n:l)/ds);hi.push(ceil(h,ds));
 }
 const out={j,lo,hi};rows.set(p,out);return out;
}
const ks=[...new Set([1,...Array.from({length:48},(_,i)=>Math.max(1,Math.round(N*((i+1)/48)**2)))])];
const scores=new Map(),delta=2n*root(1n,bb),den=nn*S**4n;

 const inRows=new Map();
 function inrow(p){
 if(inRows.has(p))return inRows.get(p);
 const P=BigInt(p),D2=2n*D,ds=P*D2*(1n<<30n),j=[],lo=[[],[]],hi=[[],[]];
 const [A,C]=log(q,P),[E,F]=log(q,q-P);
 for(let k=0n;k<=nn;k++){
  const x=k*k, b=D2-x; j.push(root(D2,b));
  for(let i=0;i<=1;i++){
    const u=i?b:x, v=D2-u;
    if(u*q<P*D2){lo[i].push(-1n);hi[i].push(-1n);continue;}
    const [G,H]=log(D2,u),[L,U]=log(D2,v);
    let l=q*(u*(A-H)+v*(E-U)),h=q*(u*(C-G)+v*(F-L));
    lo[i].push((l<0n?0n:l)/ds);hi[i].push(ceil(h,ds));
  }
 }
 const out={j,lo,hi};inRows.set(p,out);return out;
}
 function jointIn(b){
 const [p0,p1,A0,A1]=b,P=BigInt(p0),P1=BigInt(p1),l=BigInt(A0),u=BigInt(A1),a=inrow(p0),v=inrow(p1);
 let sum=0n;
 for(let k=0;k<N;k++)for(let i=0;i<=1;i++){
 const imin=i?k+1:k, imax=i?k:k+1;
 if(a.hi[i][imax]<0n)continue;
 const low=v.lo[i][imin]<0n?0n:v.lo[i][imin];
 sum+=band(l*low,u*a.hi[i][imax])*v.j[k+1];
 }
 const pref=root(100n*u*q,314n*AD*P);
 const w=(2n*v.j[N]-S)*peak, maxSpace=root(2n*P1,q*bb);
 const h0=minBand(l*v.lo[1][0],u*a.hi[1][0]);
 let err=maxSpace*(w-v.j[N]*h0);
 for(const k of ks){
 const J=v.j[k],hK=minBand(l*v.lo[1][k],u*a.hi[1][k]);
 const M=band(l*v.lo[1][k],u*a.hi[1][0]);
 const den0=BigInt(k)*S, den1=2n*den0-nn*maxSpace;
 let d=ceil(2n*P1*nn*S*S,q*bb*(den1>den0?den1:den0)); if(d>maxSpace)d=maxSpace;
 const here=maxSpace*((2n*J-S)*M-J*h0)+d*(w-v.j[N]*hK);
 if(here<err)err=here;
 }
 const e=2n*root(u,bb*AD)*band(l*v.lo[1][0],u*a.hi[1][0])*nn*S*S;
 const lower=ceil(root(100n*u,157n*AD)*w*nn*S,bb)+ceil(26n*den,bb**3n);
 return pref*(2n*S*sum+2n*nn*err)+e+lower;
 }

function evalBox(b){
 const key=b.join(':');if(scores.has(key))return scores.get(key);
 const [p0,p1,A0,A1]=b,l=BigInt(A0),u=BigInt(A1),a=row(p0),v=row(p1);
 let sum=0n;for(let k=0;k<N;k++)sum+=band(l*a.lo[k+1],u*v.hi[k])*v.j[k+1];
 const jN=v.j[N], c0=minBand(l*a.lo[0],u*v.hi[0]);
 const w=(2n*jN-S)*peak;
 let err=delta*(w-jN*c0),K=0;
 for(const k of ks){
  const cK=minBand(l*a.lo[k],u*v.hi[k]); const e=delta*((2n*v.j[k]-S)*tail(l*a.lo[k])-v.j[k]*c0)+ceil(2n*S*nn,(bb*BigInt(k)> (rt(bb)+1n)*nn ? 2n*bb*BigInt(k)-(rt(bb)+1n)*nn : bb*BigInt(k)))*(w-jN*cK);
  if(e<err){K=k;err=e;}
 }
 if(K===0)K=ks[0];
 const z=root(100n*u,157n*AD)*(2n*S*sum+nn*err)+2n*root(u,bb*AD)*tail(l*a.lo[0])*nn*S*S;
 const paired=l>=AD&&u<=8n*AD&&p0>=Q/16;
 const r=[z,K,paired?jointIn(b):0n];scores.set(key,r);return r;
}
let n=0,good=0,bad=0,worst=0n,errors=[];
function split(b,d){
 if(b[0]>=3*Q/8&&b[2]>=131072&&b[3]<=8*131072){good++;return [0];}
 const [z,k,joint]=evalBox(b);n++;
 const central=b[2]>=131072&&b[3]<=8*131072;
 const small=central&&b[1]<=Q/16;
 const extra=small?ceil(56800n*den,100000n)+ceil(170n*den,100n*bb)+ceil(26n*den,bb**3n):joint;
 const bound=central?138620:target;
 if(100000n*(z+extra)<=BigInt(bound)*den){good++;if(z>worst)worst=z;return [k];}
 if(d<=0||n>=95000){bad++;if(errors.length<6)errors.push([b,Number(z+extra)/Number(den)]);return null;}
 let opt=null;
 for(const j of [0,2])for(const m of [Math.floor((b[j]+b[j+1])/2)]){
  if(!(b[j]<m&&m<b[j+1]))continue;
  const l=b.slice(),r=b.slice();l[j+1]=m;r[j]=m;
  const [xl,,xj]=evalBox(l),[yl,,yj]=evalBox(r),x=xl+xj,y=yl+yj,c=(x>y?x:y)*3n+x+y;
  if(!opt||c<opt.c)opt={c,l,r,j,m};
 }
 if(!opt){bad++;return null;}
 return [opt.j,opt.m,split(opt.l,d-1),split(opt.r,d-1)];
}
const lo=Q/16,hi=3*Q/8,one=131072,eight=8*131072,cap=84*131072;
 const zone=(x,y)=>[2,one,split([x,y,0,one],depth),[2,eight,split([x,y,one,eight],depth),split([x,y,eight,cap],depth)]];
 const tree=[0,lo,zone(0,lo),[0,hi,zone(lo,hi),zone(hi,Q/2)]];
return {mass,N,Q,target,n,good,bad,worst:[String(worst),String(den)],errors,tree:bad?null:tree};
};
const angularAudit=(cfg)=>{
const {N,Q,mass,target,tree}=cfg;const S=2n**18n,T=2n**48n,A=131072n,step=2n**25n,one=2n**35n,D=BigInt(N)**2n,M=BigInt(Q),B=BigInt(mass);
const up=(x,y)=> x>=0n?(x+y-1n)/y:x/y;
function sqrtCeilScaled(x,y){
  const a=S*S*x,q=a/y;if(q<2n)return q*q*y===a?q:q+1n;
  let h=2n**BigInt(Math.ceil(q.toString(2).length/2));while(1){const v=(h+q/h)/2n;if(v>=h)return h*h*y===a?h:h+1n;h=v;}
}
function reduce(a,b) {let x=a,y=b;while(y){[x,y]=[y,x%y]}return [a/x,b/x];}
function atanh(c,d) {
 // Downward fixed-point term rounding. Bound dropped ticks and remainder separately.
 if(!c)return [0n,0n];
 const z=c*c,w=d*d;
 let v=c,dv=d,s=0n;
 for(let k=1n;k<40n;k+=2n){s+=2n*T*v/(k*dv); v*=z;dv*=w;}
 // 20 truncation errors, and the geometric tail upper bound at c/d ≤ 1/3.
 return [s,s+20n+up(2n*T*v*w,41n*dv*(w-z))];
}
const ln2=atanh(1n,3n), logs=new Map();
function bracket(n,dnt) {
 if(!dnt)return [0n,0n];if(n===dnt)return[0n,0n];
 const key=n+","+dnt; if(logs.has(key))return logs.get(key);
 let d=dnt,k=0n;
 while(n>=2n*d){d*=2n;k++;}
 const [c,g]=reduce(n-d,n+d),[lo,hi]=atanh(c,g);
 const r=[lo+k*ln2[0],hi+k*ln2[1]];
 logs.set(key,r);return r;
}
let p=1024n;const ep=up(T*6n*p**3n,6n*p**3n+6n*p**2n+3n*p+1n), e=[T], fx=[0n];
for(let j=1;j<=32768;j++){const a=e[j>>1];const y=j%2?up(a*a*ep,T*T):up(a*a,T);e.push(y);fx.push(up(BigInt(j)*y*S,p*T));}
const em=(T*(6n*p**3n-6n*p**2n+3n*p-1n))/(6n*p**3n);
const expFloor=[T], lowFun=[0n];
for(let i=1;i<=32768;i++){
 const q=expFloor[i>>1];
 const val=i%2?q*q*em/(T*T):q*q/T;
 expFloor.push(val);lowFun.push(BigInt(i)*val*S/(p*T));
}
const low=(a,b)=>{
 const i=Number(a/step),j=Number(up(b,step));
 if(i<0||j>32768)return 0n;
 const f=lowFun[i],g=lowFun[j];return f<g?f:g;
};
const peak=up(1000n*S,2718n);
function tail(l){return l<one?peak:fx[Number(l/step>32768n?32768n:l/step)]}
function band(l,h){return h<=one?fx[Number(up(h,step))]:tail(l)}
const points=new Map();
function row(p0){
 if(points.has(p0))return points.get(p0);
 const z=BigInt(p0),n=M*D;
 const [l1,h1]=bracket(M,z),[l2,h2]=bracket(M,M-z), nn=(z===0n?D:z*D)*(2n**30n),a=[];
 for(let j=0;j<=N;j++){
 const x=BigInt(j)**2n, u=z*x, v=n-u;
 let L,H;
 if(!z){const [l,h]=bracket(D,x);L=(D-x)*T-x*h;H=(D-x)*T-x*l;}
 else {const [l,h]=bracket(n,u),[l3,h3]=bracket(n,v);L=u*(l1-h)+v*(l2-h3);H=u*(h1-l)+v*(h2-l3);}
 a.push([L<0n?0n:L/nn,up(H,nn),sqrtCeilScaled(n,v)]);
 }
 points.set(p0,a);return a;
}

const arcRows=new Map();
function refl(p0){
 if(arcRows.has(p0))return arcRows.get(p0);
 const z=BigInt(p0),e=2n*D,d=z*e*2n**30n;
 const [L0,H0]=bracket(M,z),[L1,H1]=bracket(M,M-z),rows=[[],[]],w=[];
 for(let j=0;j<=N;j++){
 const x=BigInt(j)**2n;
 w.push(sqrtCeilScaled(e,e-x));
 for(let r=0;r<2;r++){
  const u=r?e-x:x,v=e-u;
  if(u*M<z*e){rows[r].push(null);continue;}
  const [l,h]=bracket(e,u),[f,g]=bracket(e,v);
  const lnum=M*(u*(L0-h)+v*(L1-g)),hnum=M*(u*(H0-l)+v*(H1-f));
  rows[r].push([lnum<0n?0n:lnum/d,up(hnum,d)]);
 }
 }
 const data={rows,w};arcRows.set(p0,data);return data;
}
const pivots=[...new Set([1,...Array.from({length:48},(_,i)=>Math.max(1,Math.round(N*((i+1)/48)**2)))])];
function inward(p0,p1,lo,hi,n) {
 const a=refl(p0),b=refl(p1); let integ=0n;
 for(let j=0;j<N;j++)for(let side=0;side<2;side++){
  const left=b.rows[side][j+side],right=a.rows[side][j+1-side];
  if(right)integ+=band(lo*(left?.[0]??0n),hi*right[1])*b.w[j+1];
 }
 const endLo=lo*b.rows[1][0][0],endHi=hi*a.rows[1][0][1];
 const leftLo=low(endLo,endHi),top=(2n*b.w[N]-S)*peak;
 const maxStep=sqrtCeilScaled(2n*BigInt(p1),M*B);
 let mesh=maxStep*(top-b.w[N]*leftLo);
 for(const k of pivots){
  const x=BigInt(k)*S, y=2n*x-n*maxStep;
  let d=up(2n*BigInt(p1)*n*S*S,M*B*(y>x?y:x)); if(d>maxStep)d=maxStep;
  const loAt=lo*b.rows[1][k][0],hiAt=hi*a.rows[1][k][1];
  const m=band(loAt,endHi),at=low(loAt,hiAt);
  const test=maxStep*((2n*b.w[k]-S)*m-b.w[k]*leftLo)+d*(top-b.w[N]*at);
  if(test<mesh)mesh=test;
 }
 const endTerm=2n*sqrtCeilScaled(hi,B*A)*band(endLo,endHi)*n*S*S;
 const lower=up(sqrtCeilScaled(100n*hi,157n*A)*top*n*S,B)+up(26n*den,B**3n);
 return 2n*sqrtCeilScaled(100n*hi*M,314n*A*BigInt(p0))*(S*integ+n*mesh)+endTerm+lower;
}

const todo=[[[0,Q/2,0,84*131072],tree]],den=BigInt(N)*S**4n;let count=0,fail=0,worst=0n,area=0n,skips=0,skipArea=0n;
while(todo.length){
 const [[p0,p1,l,h],node]=todo.pop();
 if(node.length===4){const[d,v,f,g]=node;if(d===0&&p0<v&&v<p1){todo.push([[p0,v,l,h],f],[[v,p1,l,h],g]);continue;}
 if(d===2&&l<v&&v<h){todo.push([[p0,p1,l,v],f],[[p0,p1,v,h],g]);continue;}throw Error("invalid split");}
 if(node.length!==1)throw Error("leaf parse");
 const [k]=node;if(k===0){
 if(p0<3*Q/8||l<131072||h>8*131072)throw Error("uncovered direct marker");
 skips++;skipArea+=BigInt(p1-p0)*BigInt(h-l);continue;
 }
 if(k<1||k>N)throw Error("pivot");
 const a=row(p0),b=row(p1),lo=BigInt(l),hi=BigInt(h),n=BigInt(N);
 let integ=0n;for(let j=0;j<N;j++)integ+=band(lo*a[j+1][0],hi*b[j][1])*b[j+1][2];
 const w=(2n*b[N][2]-S)*peak;
 let c=1n;while(c*c<B)c++;
const denLow=B*BigInt(k);
const denHigh=2n*B*BigInt(k)-c*n;
const delta=2n*sqrtCeilScaled(1n,B), whole=delta*(w-b[N][2]*low(lo*a[0][0],hi*b[0][1]));
 const split=delta*((2n*b[k][2]-S)*tail(lo*a[k][0])-b[k][2]*low(lo*a[0][0],hi*b[0][1]))
 +up(2n*S*n,denHigh>denLow?denHigh:denLow)*(w-b[N][2]*low(lo*a[k][0],hi*b[k][1]));
 const mesh=whole<split?whole:split;
 const end=2n*sqrtCeilScaled(hi,B*A)*tail(lo*a[0][0])*n*S*S;
 let val=sqrtCeilScaled(100n*hi,157n*A)*(2n*S*integ+n*mesh)+end;
 let cap=BigInt(target);
 if(l>=131072&&h<=8*131072){
 cap=138620n;
 val+=p1<=Q/16?up(56800n*den,100000n)+up(170n*den,100n*B)+up(26n*den,B**3n):inward(p0,p1,lo,hi,n);
 }
 worst=val>worst?val:worst;count++;fail+=100000n*val>cap*den?1:0;area+=BigInt(p1-p0)*BigInt(h-l);
}
return {count,fail,area:String(area),worst:[String(worst),String(den)],ln2:ln2.map(String),expTick:String(ep),rows:points.size,arcRows:arcRows.size,skips,skipArea:String(skipArea)};
};
const smallGen=(mass,N,Q=256,depth=20,target=650)=>{
const T=1n<<48n,S=1n<<18n,AD=1n<<17n,ONE=1n<<35n,U=1n<<25n,bb=BigInt(mass),q=BigInt(Q),nn=BigInt(N),D=nn*nn;
const C=(a,b)=>-((-a-(a>=0n?b-1n:0n))/b);
const ceil=(a,b)=>a>=0n?(a+b-1n)/b:a/b;
const rt=x=>{if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}};
const root=(x,y)=>rt(S*S*x/y)+1n;
const L2=195103586505159n;
const anchor=[0n,62809325909297n,114128281861724n,157517840876031n];
const logMemo=new Map();
function log(P,Q){
 if(Q===0n)return[0n,0n];
 const key=P+':'+Q;let h=logMemo.get(key);if(h)return h;
 let e=0n;while(P>2n*Q){Q*=2n;e++;}
 const a=P-Q,d=P+Q;
 if(a<0n||3n*a>d)throw Error('bad normalization');
 let x=a,y=d,b=a*a,c=d*d,z=e*L2;
 for(let i=0n;i<16n;i++){z+=(2n*T*x)/((2n*i+1n)*y);x*=b;y*=c;}
 h=[z,z+17n*(e+1n)];logMemo.set(key,h);return h;
}
const E=ceil(T*(2n*1024n**2n-2n*1024n+1n),2n*1024n**2n);
const exp=[T],tab=[0n];
for(let j=1;j<=32768;j++){const y=ceil(exp[Math.floor(j/2)]**2n,T);exp.push(j%2?ceil(y*E,T):y);tab.push(ceil(BigInt(j)*exp[j]*S,1024n*T));}
const peak=ceil(1000n*S,2718n);
function tail(x){if(x<ONE)return peak;const j=x/U;return tab[Number(j<32768n?j:32768n)];}
function band(l,h){return l>=ONE?tail(l):h<=ONE?tab[Number(ceil(h,U))]:peak;}
const rows=new Map();
function row(p){
 if(rows.has(p))return rows.get(p);
 const P=BigInt(p),n=q*D,den=P===0n?D:P*D,ds=den*(1n<<30n),j=[],lo=[],hi=[];
 for(let k=nn;k<=3n*nn;k++){
  const x=k*k, v=P*x,b=n-v;
  j.push(root(n,b));
  const [L,H]=log(x,D);
  let l,h;
  if(P===0n){l=x*(L-T)+D*T;h=x*(H-T)+D*T;}
  else {const [F,G]=log(n-P*D,b);l=v*L-b*G;h=v*H-b*F;}
  lo.push((l<0n?0n:l)/ds);hi.push(ceil(h,ds));
 }
 const out={j,lo,hi};rows.set(p,out);return out;
}
const ks=[...new Set([1,...Array.from({length:32},(_,i)=>Math.max(1,Math.round(N*(i+1)/32)))])];
const scores=new Map(),delta=2n*root(1n,bb),den=nn*S**4n;
function evalBox(b){
 const key=b.join(':');if(scores.has(key))return scores.get(key);
 const [p0,p1,A0,A1]=b,l=BigInt(A0),u=BigInt(A1),a=row(p0),v=row(p1);
 let sum=0n;for(let k=0;k<2*N;k++)sum+=band(l*a.lo[k],u*v.hi[k+1])*v.j[k+1];
 const z=root(100n*u,157n*AD)*(2n*S*sum);
 const r=[z,1];scores.set(key,r);return r;
}
let n=0,good=0,bad=0,worst=0n,errors=[];
function split(b,d){
 const [z,k]=evalBox(b);n++;
 if(10000n*z<=BigInt(target)*den){good++;if(z>worst)worst=z;return [k];}
 if(d<=0||n>=20000){bad++;if(errors.length<6)errors.push([b,Number(z)/Number(den)]);return null;}
 let opt=null;
 for(const j of [0,2])for(const m of [Math.floor((b[j]+b[j+1])/2)]){
  if(!(b[j]<m&&m<b[j+1]))continue;
  const l=b.slice(),r=b.slice();l[j+1]=m;r[j]=m;
  const x=evalBox(l)[0],y=evalBox(r)[0],c=(x>y?x:y)*3n+x+y;
  if(!opt||c<opt.c)opt={c,l,r,j,m};
 }
 if(!opt){bad++;return null;}
 return [opt.j,opt.m,split(opt.l,d-1),split(opt.r,d-1)];
}
const tree=split([0,Q/16,131072,8*131072],depth);
return {mass,N,Q,target,n,good,bad,worst:[String(worst),String(den)],errors,tree:bad?null:tree};
};
const smallAudit=(cfg)=>{
const {N,Q,mass,target,tree}=cfg;const S=2n**18n,T=2n**48n,A=131072n,step=2n**25n,one=2n**35n,D=BigInt(N)**2n,M=BigInt(Q),B=BigInt(mass);
const up=(x,y)=> x>=0n?(x+y-1n)/y:x/y;
function sqrtCeilScaled(x,y){
  const a=S*S*x,q=a/y;if(q<2n)return q*q*y===a?q:q+1n;
  let h=2n**BigInt(Math.ceil(q.toString(2).length/2));while(1){const v=(h+q/h)/2n;if(v>=h)return h*h*y===a?h:h+1n;h=v;}
}
function reduce(a,b) {let x=a,y=b;while(y){[x,y]=[y,x%y]}return [a/x,b/x];}
function atanh(c,d) {
 // Downward fixed-point term rounding. Bound dropped ticks and remainder separately.
 if(!c)return [0n,0n];
 const z=c*c,w=d*d;
 let v=c,dv=d,s=0n;
 for(let k=1n;k<40n;k+=2n){s+=2n*T*v/(k*dv); v*=z;dv*=w;}
 // 20 truncation errors, and the geometric tail upper bound at c/d ≤ 1/3.
 return [s,s+20n+up(2n*T*v*w,41n*dv*(w-z))];
}
const ln2=atanh(1n,3n), logs=new Map();
function bracket(n,dnt) {
 if(!dnt)return [0n,0n];if(n===dnt)return[0n,0n];
 const key=n+","+dnt; if(logs.has(key))return logs.get(key);
 let d=dnt,k=0n;
 while(n>=2n*d){d*=2n;k++;}
 const [c,g]=reduce(n-d,n+d),[lo,hi]=atanh(c,g);
 const r=[lo+k*ln2[0],hi+k*ln2[1]];
 logs.set(key,r);return r;
}
let p=1024n;const ep=up(T*6n*p**3n,6n*p**3n+6n*p**2n+3n*p+1n), e=[T], fx=[0n];
for(let j=1;j<=32768;j++){const a=e[j>>1];const y=j%2?up(a*a*ep,T*T):up(a*a,T);e.push(y);fx.push(up(BigInt(j)*y*S,p*T));}
const peak=up(1000n*S,2718n);
function tail(l){return l<one?peak:fx[Number(l/step>32768n?32768n:l/step)]}
function band(l,h){return h<=one?fx[Number(up(h,step))]:tail(l)}
const points=new Map();
function row(p0){
 if(points.has(p0))return points.get(p0);
 const z=BigInt(p0),n=M*D, nn=(z===0n?D:z*D)*(2n**30n),a=[];
 for(let j=N;j<=3*N;j++){
 const x=BigInt(j)**2n, u=z*x, v=n-u,[l,h]=bracket(x,D);
 let L,H;
 if(!z){L=D*T+x*(l-T);H=D*T+x*(h-T);}
 else{const [l3,h3]=bracket(n-z*D,v); L=u*l-v*h3;H=u*h-v*l3;}
 a.push([L<0n?0n:L/nn,up(H,nn),sqrtCeilScaled(n,v)]);
 }
 points.set(p0,a);return a;
}
const todo=[[[0,Q/16,131072,8*131072],tree]],den=BigInt(N)*S**4n;let count=0,fail=0,worst=0n,area=0n;
while(todo.length){
 const [[p0,p1,l,h],node]=todo.pop();
 if(node.length===4){const[d,v,f,g]=node;if(d===0&&p0<v&&v<p1){todo.push([[p0,v,l,h],f],[[v,p1,l,h],g]);continue;}
 if(d===2&&l<v&&v<h){todo.push([[p0,p1,l,v],f],[[p0,p1,v,h],g]);continue;}throw Error("invalid split");}
 if(node.length!==1)throw Error("leaf parse");
 const [k]=node;if(k<1||k>N)throw Error("pivot");
 const a=row(p0),b=row(p1),lo=BigInt(l),hi=BigInt(h),n=BigInt(N);
 let integ=0n;for(let j=0;j<2*N;j++)integ+=band(lo*a[j][0],hi*b[j+1][1])*b[j+1][2];
 const val=sqrtCeilScaled(100n*hi,157n*A)*2n*S*integ;
 worst=val>worst?val:worst;count++;fail+=10000n*val>BigInt(target)*den?1:0;area+=BigInt(p1-p0)*BigInt(h-l);
}
return {count,fail,area:String(area),worst:[String(worst),String(den)],ln2:ln2.map(String),expTick:String(ep),rows:points.size};
};
const f=directGen(64,2048,2048,27,65053);
if(f.counter.fail||f.counter.leaves!==7174||!f.roots)throw Error("finite generation");
const fd=directAudit({N:2048,Q:2048,mass:64,target:65053,roots:f.roots});
if(fd.bad||fd.roots!==129||fd.leaves!==7174||fd.worst!=="24971333097847752"||fd.tileArea!=="17347248128")throw Error("finite replay");
const g=angularGen(64,2048,2048,27,65053);
if(g.bad||g.good!==1225||!g.tree)throw Error("angular generation");
const ga=angularAudit(g);
if(ga.fail||ga.count!==1224||ga.skips!==1||ga.worst[0]!=="13395109179862222537359360"||ga.area!=="11039408128"||ga.skipArea!=="234881024")throw Error("angular replay");
const h=smallGen(64,768,512,23,5600);
if(h.bad||h.good!==15||!h.tree)throw Error("small generation");
const hi=smallAudit(h);
if(hi.fail||hi.count!==15||hi.worst[0]!=="2021409604477027386130432")throw Error("small replay");
for(const [name,obj] of [["finite",fd],["angular",ga],["small",hi]])console.log(name,JSON.stringify(obj));
```
