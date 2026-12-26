# Sharp ordinary binomial KL MGF coefficient: assembled written proof

**Status:** written computer-assisted argument with independent exact-arithmetic replay; analytic proof awaits independent review and the complete result has not been verified in Lean. No publication-priority claim.

For X~Bin(n,p), n≥1, write D_k=n KL(k/n||p) and M(s)=E exp(s D_X), interpreting p=0 or p=1 as their deterministic laws. The assembled bound is

    2 a^(3/2) M′(1−a) ≤ 2 log 2      (0<a≤1),
    M(s) ≤ 1+2 log 2 ((1−s)^(-1/2)−1)      (0≤s<1).

To integrate, use M(0)=1 and M′(s)≤log 2·(1−s)^(-3/2). The coefficient is optimal *within this functional form*: at n=1, p=1/2 one has M(s)=2^s, so the derivative at zero is log 2 and the derivative of the excess factor at zero is 1/2. The n=2, p=1/2 case attains the same derivative equality. There is no claim that this is the exact pointwise envelope at all positive s.

## Dependency and coverage

By reflection take p≤1/2, set B=np and τ=aB. The identity used in every sector is `2a^(3/2) M′(1−a) = 2 sqrt(a) sum_k m_k h(aD_k)`, with fitted binomial weights m_k and h(z)=z exp(−z). In sectors using the global inward signed cap 2/e, the dependency is the [pinned written proof](https://github.com/derekblair/math-proofs/blob/64af3491f3ead6f354752da01836d180072a6b3c/research/reports/agrawal-one-sided-excess/sparse/DERIVATIVE-SHARP-FULL.md). The known signed Lean gap at n=385–1023 remains a gap for this full theorem.

1. [Minority mean B≥64](B64-EXTENSION.md), plus its predecessor addenda. This covers both sides via angular/direct paired checks and explicit high-tilt analysis.
2. [Small-mean sectors](SMALL-MEAN-SECTORS.md): all n≤2; B≤1/2 for n≥2; B≤64 with p≤1/64 or p≥1/8; and τ≤1/4 for p≤1/8 and B≥1/2.
3. The residual medium-probability sector, p∈[1/64,1/8], B∈[1/2,64], is split at B=16 below. Endpoints may be covered twice; no assumption of disjointness is needed.

## Medium probability, B≤16

For B≥1/2 and p≤1/8, n≥4; p≥1/64 and B≤16 give n≤1024. Enumerate n=4,…,1024, p∈[max(1/64,1/(2n)),min(1/8,16/n)] and all a∈[0,1], rounding p endpoints outward onto the p grid. Use the exact fitted weight m_k=binom(n,k) k^k(n−k)^(n−k)/n^n, with 0^0=1. As in the small-mean proof, KL is endpoint-bounded and vanishes at p=k/n. The independent replay verified 93,206 leaves over 1,021 roots.

## Medium probability, B≥16

For 16≤B≤64 and p∈[1/64,1/8], n∈[128,4096]. The new cover groups n rather than enumerating all n from scratch. Split the support k into k≤n/2 and k>n/2. For the lower side put j=k and p′=p; for the upper reflect j=n−k and p′=1−p. Thus each side sums over j with integer admissibility n≥2j or n≥2j+1 respectively, and the two halves never double-count. Fitted weights are unchanged by reflection.

For fixed j, F(n,p′)=n KL(j/n||p′) decreases and then increases separately in each coordinate, with minimum at np′=j. Indeed ∂_n F=log((1−j/n)/(1−p′)) and ∂_{p′} F=(np′−j)/(p′(1−p′)). Therefore an upper bound over a rectangle is the maximum of its four corner values. If the rectangle is entirely on one side of np′=j, both coordinates are monotone in the same direction, so take the appropriate corner for a lower bound. Otherwise use zero. Narrow the n lower endpoint to max(n_L,2j+side) for each count. The fitted-mass proof in SMALL-MEAN-SECTORS gives m_j≤v_j/sqrt(1−j/n), v_j=e^(−j)j^j/j!, with m_0=1. That denominator is bounded at the count-specific lower n. Apply the unimodal h interval bound and 2 sqrt(a_U), summing all potential j in the box.

For the arithmetic tree, intersect p with the outward-rounded interval [16/n_U,64/n_L]. Empty intersections contain no target; when the resulting box has maximum a p n≤1/4, use the written small-tilt lemma instead of a numerical score. The verifier independently checks both skip reasons. Split n into closed, disjoint integer intervals [l,c] and [c+1,h]; split p and a into closed intervals sharing only boundary. The checker verifies that each integer n is covered, including the upper endpoint 4096, and independently replays all non-skipped boxes against 1.3862<2 log2.

## What this improves

[Agrawal (2019), Conjecture IV.1](https://arxiv.org/html/1904.02291#S4.SS1) uses coefficient 2 in the same functional form. Kang's [October preprint](https://doi.org/10.5281/zenodo.23810421) reports that bound via the one-sided result. The present draft targets the stronger sharp coefficient, not priority for the original conjecture. Relative to separately adding two sharp signed coefficients 2/e, the ordinary coefficient falls from 4/e≈1.47152 to 2 log 2≈1.38629. The distinction matters because the two signs need not attain their individual worst cases together.

Set H(s)=1+2 log 2((1−s)^(-1/2)−1). The corresponding multinomial bound is H(s)^(k−1) for an alphabet of size k. By the KL chain rule, separate one category against all others, condition on its binomial count, and apply the same universal binomial bound iteratively to the conditional multinomial. When no observations remain the conditional factor is 1. This is Agrawal's reduction with the sharper binary input. It is also written only.

## Reproduction and review

The new medium-probability certificates are regenerated and checked by the code below. Use the prior addenda and the pinned signed proof for the other sectors. Each verifier recomputes directed logs/exp/square roots and does not trust the generator's numerical bound. This independently checks arithmetic and finite geometric coverage, not the analytic lemmas. A targeted next step for Lean is to specialize the grouped kernel evaluator and precompute exact fitted PMF weights and count-side log intervals; the three positive scalar factors and skip conditions should be separate lemmas.

The grouped cover has 31 consecutive roots, 29,761 arithmetic leaves, and 1,097 independently validated skips. Its exact maximum numerator is 6546088872584794570288 over 4722366482869645213696 in the 2^72-scale score, and total n-weighted area is 116530348032 in ticks. The direct small-band cover plus arithmetic grouped cover contributes 122,967 new exact checks. Save the block below as `replay-medium-sectors.cjs` and run `node replay-medium-sectors.cjs`. The finite cover is comparatively large and may take minutes.

```javascript
"use strict";
const finiteGen=(mass,N,Q=256,depth=20,target=650)=>{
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
 const divisor=1n<<30n;
 const out=records.arr.map(([k,m,w,lk,lm])=>{
 const a=k*(xL-lk[1])+m*(yL-lm[1]);
 const b=k*(xH-lk[0])+m*(yH-lm[0]);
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
 return 2n*root(H,AD)*total;
}
const counter={leaves:0,nodes:0,fail:0,max:0n};let errors=[];
const directRoots=[];
for(let n=4;n<=depth;n++){
  const lo=Math.max(Q/64,Math.floor(Q/(2*n))),hi=Math.min(Q/8,Math.ceil(Q*16/n));
  if(lo>hi)continue;
  const D=S**3n;
  function rec(b,d){
    counter.nodes++;
    const [p0,p1,l,h]=b;
    const z=direct(n,p0,p1,l,h);
    if(100000n*z<=138620n*D){counter.leaves++;if(z>counter.max)counter.max=z;return [1];}
    if(d===0||counter.nodes>760000){counter.fail++;if(errors.length<8)errors.push([n,b,Number(z)/Number(D)]);return null;}
    let best=null;
    for(const j of [0,2]){
      const cut=Math.floor((b[j]+b[j+1])/2);if(b[j]>=cut||cut>=b[j+1])continue;
      const left=b.slice(),right=b.slice();left[j+1]=cut;right[j]=cut;
      const l=direct(n,...left),r=direct(n,...right),score=3n*(l>r?l:r)+l+r;
      if(!best||score<best.score)best={j,cut,left,right,score};
    }
    if(!best){counter.fail++;return null;}
    return [best.j,best.cut,rec(best.left,d-1),rec(best.right,d-1)];
  }
  directRoots.push([n,[lo,hi,0,131072],rec([lo,hi,0,131072],26)]);
}
return {counter:{...counter,max:String(counter.max),den:String(S**3n)},errors,roots:counter.fail?null:directRoots};};
const finiteAudit=(cfg)=>{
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
const maxOrder=1024,fs=[1n];for(let i=1;i<=maxOrder;i++)fs.push(fs[i-1]*BigInt(i));
const base=S**3n;let worst=0n,bad=0,leaves=0,roots=0;
let area=0n,diag=[];
for(const [n,box,tree] of cfg.roots) {
 if(n!==roots+4)throw Error("missing order");
 const nB=BigInt(n),q=M;
 const l0=Number(BigInt(Q)/(2n*nB)),h1=Number(up(16n*BigInt(Q),nB));
 const lo=l0>Q/64?l0:Q/64,hi=h1<Q/8?h1:Q/8;
 if(box.join()!==[lo,hi,0,131072].join())throw Error("root mismatch");
 roots++;
 const weights=[],l1=[],l2=[],den=nB**nB;
 for(let k=0;k<=n;k++){
  const j=BigInt(k),m=nB-j,c=fs[n]/(fs[k]*fs[n-k]);
  weights.push(up(S*c*j**j*m**m,den));
  l1.push(bracket(nB,j));l2.push(bracket(nB,m));
 }
 const rows=new Map(),terms=(p)=>{
  if(rows.has(p))return rows.get(p);
  const x=BigInt(p),a=bracket(q,x),b=bracket(q,q-x),div=2n**30n;
  const order=weights.map((_,i)=>{
   const k=BigInt(i),h=nB-k;
   const l=k*(a[0]-l1[i][1])+h*(b[0]-l2[i][1]);
   const u=k*(a[1]-l1[i][0])+h*(b[1]-l2[i][0]);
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
  const z=2n*sqrtCeilScaled(U,A)*sum;
  if(100000n*z>138620n*base){bad++;if(diag.length<5)diag.push([n,p0,p1,a0,a1,String(z)]);}
  if(z>worst)worst=z;leaves++;area+=BigInt(p1-p0)*BigInt(a1-a0);
 }
}
if(roots!==1021)throw Error("order count");
return {roots, leaves, bad, worst:String(worst),scale:String(base),tileArea:String(area),diag};
};
const groupedGen=(mass,N,Q=256,depth=20,target=650)=>{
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

const weights=[S];let upE=1n,expDen=1n,fac=1n;
for(let k=1n;k<=2048n;k++){upE*=exp[1024];expDen*=T;fac*=k;weights.push(ceil(S*k**k*upE,expDen*fac));}
const maxN=depth,step=N,entire=[];
for(let n0=mass;n0<=maxN;n0+=step){
 logMemo.clear();
 const n1=Math.min(n0+step-1,maxN),scores=new Map(),rates=new Map();
 function rate(n,k,p){
  const id=n+":"+k+":"+p;if(rates.has(id))return rates.get(id);
  const A=BigInt(n),B=BigInt(k),P=BigInt(p),C=A-B;
  const u=log(q,P),v=log(q,q-P),x=log(A,B),y=log(A,C),d=2n**30n;
  const lo=B*(u[0]-x[1])+C*(v[0]-y[1]),hi=B*(u[1]-x[0])+C*(v[1]-y[0]);
  const z=[lo>0n?lo/d:0n,ceil(hi,d)];rates.set(id,z);return z;
 }
 function clip(b){
  const [n,N,p,P,a,A]=b,l=Math.max(p,Math.floor(16*Q/N)),h=Math.min(P,Math.ceil(64*Q/n));
  if(l>h||4*A*h*N<=Number(AD)*Q)return null;
  return [n,N,l,h,a,A];
 }
 const base=S**4n;
 function E(b){
  const id=b.join();if(scores.has(id))return scores.get(id);
  const d=clip(b);if(!d)return 0n;
  const [n,N,p,P,lo,hi]=d,L=BigInt(lo),H=BigInt(hi);let sum=0n;
  for(let k=0;k<=Math.floor(N/2);k++)for(let side=0;side<2;side++){
   const m=Math.max(n,2*k+side);if(m>N)continue;
   const u=side?Q-P:p,v=side?Q-p:P;
   const zA=rate(m,k,u),zB=rate(m,k,v),zC=rate(N,k,u),zD=rate(N,k,v);
   const low=k*Q<m*u?zA[0]:k*Q>N*v?zD[0]:0n;
   let high=zA[1];for(const x of [zB[1],zC[1],zD[1]])if(x>high)high=x;
   sum+=weights[k]*root(BigInt(m),BigInt(m-k))*band(L*low,H*high);
  }
  const z=2n*root(H,AD)*sum;scores.set(id,z);return z;
 }
 let leaves=0,skip=0,bad=0,nodes=0,worst=0n;const errors=[];
 function rec(b,d){
  nodes++;if(!clip(b)){skip++;return[0];}
  const y=E(b);
  if(100000n*y<=138620n*base){leaves++;if(y>worst)worst=y;return[1];}
  if(d===0||nodes>50000){bad++;if(errors.length<6)errors.push([b,Number(y)/Number(base)]);return null;}
  let best;
  for(const j of [0,2,4]){
   const m=Math.floor((b[j]+b[j+1])/2);
   if(j===0?b[j]>m||m>=b[j+1]:b[j]>=m||m>=b[j+1])continue;
   const l=b.slice(),r=b.slice();l[j+1]=m;r[j]=m+(j===0?1:0);
   const x=E(l),z=E(r),obj=3n*(x>z?x:z)+x+z;
   if(!best||obj<best.obj)best={l,r,j,m,obj};
  }
  if(!best){bad++;return null;}
  return [best.j,best.m,rec(best.l,d-1),rec(best.r,d-1)];
 }
 const b=[n0,n1,Q/64,Q/8,0,131072],tree=rec(b,30);
 entire.push({root:b,tree:bad?null:tree,leaves,skip,bad,nodes,worst:String(worst),errors});if(bad)break;
}
return {entire,scale:String(S**4n)};
};
const groupedAudit=(cfg)=>{
const {N,Q,mass,target}=cfg;const S=2n**18n,T=2n**48n,A=131072n,step=2n**25n,one=2n**35n,D=BigInt(N)**2n,M=BigInt(Q),B=BigInt(mass);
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

const {root,tree}=cfg.group;
const [nl,nu]=root;
if(root.join()!==[nl,nu,Q/64,Q/8,0,131072].join())throw Error("root geometry");
const Pmass=[S];let ef=1n,tf=1n,fac=1n;
for(let k=1n;k<=BigInt(Math.floor(nu/2));k++){ef*=e[1024];tf*=T;fac*=k;Pmass.push(up(S*ef*k**k,tf*fac));}
const Z=S**4n,memo=new Map();let count=0,skips=0,fail=0,worst=0n,vol=0n;
const errors=[];
function rate(n,k,P){
 const key=n+":"+k+":"+P;if(memo.has(key))return memo.get(key);
 const N=BigInt(n),K=BigInt(k),C=N-K,p=BigInt(P),d=2n**30n;
 const [p0,p1]=bracket(M,p),[q0,q1]=bracket(M,M-p),[u0,u1]=bracket(N,K),[v0,v1]=bracket(N,C);
 const l=K*(p0-u1)+C*(q0-v1),h=K*(p1-u0)+C*(q1-v0);
 const y=[l>0n?l/d:0n,up(h,d)];memo.set(key,y);return y;
}
const todo=[[root,tree]];
while(todo.length){
 const [b,t]=todo.pop(),[n,N,pp,PP,a,H]=b;
 if(t.length===4){
 const [axis,x,lo,hi]=t,j=axis;
 if(![0,2,4].includes(j)||!Number.isInteger(x)||(j===0?x<b[j]||x>=b[j+1]:x<=b[j]||x>=b[j+1]))throw Error("invalid split: "+b);
 const l=b.slice(),h=b.slice();l[j+1]=x;h[j]=x+(j===0?1:0);todo.push([l,lo],[h,hi]);continue;}
 if(t.length!==1)throw Error("unknown leaf");
 vol+=BigInt(N-n+1)*BigInt(PP-pp)*BigInt(H-a);
 const lower=Number(16n*M/BigInt(N)),upper=Number(up(64n*M,BigInt(n)));
 const p=pp>lower?pp:lower,P=PP<upper?PP:upper,empty=p>P||4n*BigInt(H)*BigInt(P)*BigInt(N)<=A*M;
 if(t[0]===0){if(!empty)throw Error("bad skip");skips++;continue;}
 if(t[0]!==1||empty)throw Error("bad arithmetic leaf");
 const aa=BigInt(a),hh=BigInt(H);
 let sum=0n;
 for(let k=0;k<=N/2;k++)for(let r=0;r<2;r++){
 const m=Math.max(n,2*k+r);if(m>N)continue;
 const L=r?Q-P:p,U=r?Q-p:P;
 const rows=[rate(m,k,L),rate(m,k,U),rate(N,k,L),rate(N,k,U)];
 const cut=k*Q<m*L?rows[0][0]:k*Q>N*U?rows[3][0]:0n;
 const ceilMax=rows.reduce((z,v)=>v[1]>z?v[1]:z,0n);
 sum+=Pmass[k]*sqrtCeilScaled(BigInt(m),BigInt(m-k))*band(aa*cut,hh*ceilMax);
 }
 const value=2n*sqrtCeilScaled(hh,A)*sum;
 if(value*100000n>138620n*Z){fail++;if(errors.length<6)errors.push([b,String(value)]);}
 if(value>worst)worst=value;count++;
}
const total=BigInt(nu-nl+1)*BigInt(Q/8-Q/64)*131072n;
if(vol!==total)throw Error("partition volume");
return {nl,nu,count,skips,fail,worst:String(worst),scale:String(Z),volume:String(vol),errors};
};
const f=finiteGen(16,2048,2048,1024,65053);
if(f.counter.fail||f.counter.leaves!==93206||!f.roots)throw Error("small-band generation");
const fd=finiteAudit({N:2048,Q:2048,mass:16,target:65053,roots:f.roots});
if(fd.bad||fd.roots!==1021||fd.leaves!==93206||fd.worst!=="24971550943816908"||fd.tileArea!=="8713928704")throw Error("small-band replay");
console.log("small band",JSON.stringify(fd));
let leaves=0,skips=0,groups=0,prev=127,volume=0n,max=0n;
for(const [nl,step,nu] of [[128,129,256],[257,128,1024],[1025,128,4096]]){
 const g=groupedGen(nl,step,2048,nu,65053);
 for(const x of g.entire){
  if(x.bad||!x.tree||x.root[0]!==prev+1)throw Error("missing grouped root");
  const a=groupedAudit({N:2048,Q:2048,mass:64,target:65053,group:x});
  if(a.fail||a.count!==x.leaves||a.skips!==x.skip||a.nl!==x.root[0]||a.nu!==x.root[1])throw Error("group replay");
  prev=a.nu;groups++;leaves+=a.count;skips+=a.skips;volume+=BigInt(a.volume);
  if(BigInt(a.worst)>max)max=BigInt(a.worst);
 }
 if(prev!==nu)throw Error("group endpoint");
}
if(groups!==31||leaves!==29761||skips!==1097||volume!==116530348032n||max!==6546088872584794570288n)throw Error("group aggregate");
console.log("grouped",JSON.stringify({groups,leaves,skips,max:String(max),volume:String(volume)}));
```
