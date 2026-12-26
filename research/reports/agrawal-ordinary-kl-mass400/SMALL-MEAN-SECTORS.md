# Ordinary binomial KL: small mean sectors

This adds several regions below the [minority mean 64 bound](B64-EXTENSION.md) for the same derivative and MGF coefficient 2 log 2. All results are written proofs with exact arithmetic where indicated. No independent review of analytic arguments or Lean verification yet. By reflection write p=min(p,1−p), B=np, τ=aB and 0<a≤1. The new regions are:

- n=1 or n=2 at every p, a.
- B≤1/2 for n≥2.
- p≥1/8, B≤64 for n≥3 (necessarily n≤512).
- p≤1/64, B≤64 at every tilt.
- p≤1/8 and B≥1/2 for τ≤1/4.

Together with B≥64, the only region not covered by these checks lies in 1/64<p<1/8, 1/2<B<64, τ>1/4. The written signed 2/e dependency (#218) retains an n=385–1023 Lean gap; no global proof or priority claim.

## Small B, small τ, and sample sizes one and two

In the outward sign for B<1 only k=0 contributes, with exact score a[−n log(1−p)]. For B≤7/16, Bernoulli's inequality gives (1−B/n)^n≥1−B≥9/16. For n≥2 and B≤1/2, the same lower follows from monotonicity of x log(1−B/x) for x≥2 and (1−B/2)^2≥9/16; its derivative is nonnegative by log(1+y)≤y. Thus z≤log(16/9)<.577<1, and the scaled outward term is ≤2 h(log(16/9))<(9/8)·.577=.649125. Here exp(.577)>16/9 by the positive series through degree 4. Add signed inward 2/e.

For p≤1/8 and B≥1/2, the outward fitted mass sum is at most 1+2sqrt(B/π) by Stirling on k≥1 up through B≤n/2. The maximum outward rate per B is −log(1−p)/p≤8/7. If τ≤.28, the scaled outward result is at most 2(sqrt2+2/sqrtπ) sqrtτ h((8/7)τ)<.630: h increases up to .32, and exp(.32)≥1+.32+.32²/2. Add signed 2/e for the inward part. The compact certificate below uses only the subrange τ≤1/4 of this analytic result.

For n=1 and p≥7/16 all scores D_k≤log(16/7)<3/2, so each 2a^(3/2)m_k D_k exp(−aD_k) increases in a∈[0,1]. At a=1 their sum is 2H(p)≤2log2. For n=2 and p≥61/128 the same holds because max D_k≤2log(128/61)<3/2 (exp(.75)>128/61 by degree 3). At a=1, E[D_X]=2[H(p)−2p(1−p)log2], increasing up to p=1/2 because log((1−p)/p)=2 atanh(1−2p)≥2(1−2p) and log2<1. At p=1/2, E[D_X]=log2. The remaining n=2 sector p∈[1/4,61/128] and all a is checked directly, 2,056 leaves. Both n=1 and n=2 have equality at p=1/2,a=1, so any all-parameter MGF excess coefficient must be at least 2 log 2 from the derivative at s=0.

## Direct finite-order certificates

For p≥1/8 and B≤64, use n=3,…,512 and p∈[1/8,min(1/2,64/n)], with upper endpoint rounded outward. Just as in the B64 direct checker, fitted coefficients are exact factorial ratios. In this sector use a∈[0,1] directly, score n KL(k/n||p), and prefactor 2 sqrt(a). KL decreases then increases in p around p=k/n. Bound the interval by endpoint rates, with lower rate zero if it crosses the count fraction. That code also checks the middle n=2 sector from the preceding proof. The finite n≥3 replay covers 510 roots and 104,665 interval leaves at cap 1.3862.

## Small probability compact certificate

For p≤1/64, 1/2≤B≤64, and τ≥1/4, retain counts k≤32B in a three-variable box. Put x=k/B so q=k/n=px≤1/2 and K_p(x)=KL(px||p)/p. For fixed x, K increases with p by its integral representation with denominator y(1−py), integrating over [1,x] against (x−y) for x≥1 and over [x,1] against (y−x) for x≤1. For fixed p the score decreases then increases in x around 1. In each box allow all k≤floor(32 B_U), use x_L=k/B_U and x_U=min(32,k/B_L), and clamp τ_U≤B_U. Simple endpoint boxes enclose h with lower rate zero on crossing x=1.

For k≥1 the fitted binomial mass m_k is at most v_k/sqrt(1−k/n), with v_k=e^(−k) k^k/k!. Indeed write f(x)=log(1−x), q=k/n. The log of m_k/v_k is sum_{i=0}^{k−1} f(i/n)−n∫_0^q f. The composite trapezoid sum is at most its integral by concavity, and the difference from the left sum is (f(0)−f(q))/2. Use the exact k=0 weight 1. The two checkers separately enclose the Poisson weight with directed exp anchors and factorials, and round the square-root correction upward. The adaptive cover is seven dyadic B roots. It checked 728 nonempty arithmetic leaves and 25 geometric leaves wholly outside τ≤B.

For omitted k>32B, log32−1>2.4 implies z≥.60k/B≥19.2 by the Poisson lower KL bound and τ≥.25. There h(z)≤exp(−.75z). For q≤1/2, use fitted mass ≤1/sqrt(π k) and k>32B in a geometric sum; 1−exp(−.45/B)≥.15/B for B≥1/2. Together with sqrtτ≤8 the charge is <11 exp(−14.4). For q>1/2, z≥.30/p from q>1/2, and the fitted mass is at most 1+sqrt(2n/π) over that entire reflected half. Hence this charge is ≤(2+12.8/sqrt p) exp(−.225/p), decreasing in 1/p≥64, and at most 104.4 exp(−14.4). Their sum is <.0001 by exp(14.4)>1,500,000 (positive series through degree 18). The compact arithmetic cap 1.3861 plus the omitted tail is <1.3862<2 log 2.

## Reproduction

Save the code block as `replay-small-sectors.cjs` and run Node. Replays are separate implementations of interval arithmetic and shape checking. They do not constitute independent review of the analytic steps or Lean verification.

```javascript
"use strict";
const n2Gen=(mass,N,Q=256,depth=20,target=650)=>{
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
for(let n=2;n<=depth;n++){
  const lo=Q/4,hi=61*Q/128;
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
  directRoots.push([n,[lo,hi,0,131072],rec([lo,hi,0,131072],26)]);
}
return {counter:{...counter,max:String(counter.max),den:String(S**3n)},errors,roots:counter.fail?null:directRoots};};
const n2Audit=(cfg)=>{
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
const maxOrder=2,fs=[1n];for(let i=1;i<=maxOrder;i++)fs.push(fs[i-1]*BigInt(i));
const base=S**3n;let worst=0n,bad=0,leaves=0,roots=0;
let area=0n,diag=[];
for(const [n,box,tree] of cfg.roots) {
 if(n!==roots+2)throw Error("missing order");
 const nB=BigInt(n),q=M;
 const lo=Q/4,hi=61*Q/128;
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
if(roots!==1)throw Error("order count");
return {roots, leaves, bad, worst:String(worst),scale:String(base),tileArea:String(area),diag};
};
const n3Gen=(mass,N,Q=256,depth=20,target=650)=>{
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
for(let n=3;n<=depth;n++){
  const lo=Q/8,hi=Math.min(Q/2,Math.ceil(Q*64/n));
  if(lo>hi)continue;
  const D=S**3n;
  function rec(b,d){
    counter.nodes++;
    const [p0,p1,l,h]=b;
    const z=direct(n,p0,p1,l,h);
    if(100000n*z<=138620n*D){counter.leaves++;if(z>counter.max)counter.max=z;return [1];}
    if(d===0||counter.nodes>400000){counter.fail++;if(errors.length<8)errors.push([n,b,Number(z)/Number(D)]);return null;}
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
const n3Audit=(cfg)=>{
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
const maxOrder=512,fs=[1n];for(let i=1;i<=maxOrder;i++)fs.push(fs[i-1]*BigInt(i));
const base=S**3n;let worst=0n,bad=0,leaves=0,roots=0;
let area=0n,diag=[];
for(const [n,box,tree] of cfg.roots) {
 if(n!==roots+3)throw Error("missing order");
 const nB=BigInt(n),q=M;
 const lo=Q/8,hi=Number(up(64n*BigInt(Q),nB)<BigInt(Q/2)?up(64n*BigInt(Q),nB):BigInt(Q/2));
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
if(roots!==510)throw Error("order count");
return {roots, leaves, bad, worst:String(worst),scale:String(base),tileArea:String(area),diag};
};
const lowGen=(mass,N,Q=256,depth=20,target=650)=>{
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

const G=256n, cut=32n, Qp=BigInt(Q), pCap=Q/64, bMin=128, bMax=16384;
const normal=(x,y)=> x>=y?log(x,y):(()=>{const r=log(y,x);return[-r[1],-r[0]]})();
const wt=[S];let inv=1n,denE=1n,fn=1n;
for(let k=1n;k<=2048n;k++){inv*=exp[1024];denE*=T;fn*=k;wt.push(ceil(S*inv*k**k,denE*fn));}
const rateCache=new Map();
function rate(p,xn,xd) {
 const key=p+':'+xn+':'+xd; if(rateCache.has(key))return rateCache.get(key);
 const P=BigInt(p),X=xn===0n?[0n,0n]:normal(xn,xd);
 let lower,upper,div;
 if(!P){
  lower=(xd-xn)*T+xn*X[0];upper=(xd-xn)*T+xn*X[1];div=xd*(1n<<30n);
 }else{
  const w=Qp*xd-P*xn;
  if(w<=0n)throw Error("not compact");
  const L=normal(w,(Qp-P)*xd);
  lower=P*xn*X[0]+w*L[0];upper=P*xn*X[1]+w*L[1];div=P*xd*(1n<<30n);
 }
 const xx=[lower>0n?lower/div:0n,ceil(upper,div)];rateCache.set(key,xx);return xx;
}
const base=S**4n, memo=new Map();
function score(b){
 const key=b.join();if(memo.has(key))return memo.get(key);
 const [p0,p1,b0,b1,t0,t1]=b,blo=BigInt(b0),bhi=BigInt(b1),p=BigInt(p1),lo=BigInt(t0),hi=BigInt(Math.min(t1,b1*512));
 if(lo>hi)return 0n;
 let s=0n;
 for(let j=0n;j<=cut*bhi/G;j++){
  const x=j*G, ex=x>cut*blo?cut*blo:x;
  const ru=rate(p1,ex,blo),rl=rate(p1,x,bhi),r=ru[1]>rl[1]?ru[1]:rl[1];
  const l=ex<blo?rate(p0,ex,blo)[0]:x>bhi?rate(p0,x,bhi)[0]:0n;
  const jh=root(Qp*blo,Qp*blo-p*ex);
  s+=wt[Number(j)]*jh*band(lo*l,hi*r);
 }
 const z=2n*root(hi*G,AD*blo)*s;
 memo.set(key,z);return z;
}
let leaves=0,skips=0,nodes=0,fail=0,worst=0n;const errors=[],roots=[];
function rec(b,d){
 nodes++;
 if(b[4]>b[3]*512){skips++;return[0];}
 const z=score(b);if(100000n*z<=138610n*base){leaves++;if(z>worst)worst=z;return[1];}
 if(d===0||nodes>50000){fail++;if(errors.length<8)errors.push([b,Number(z)/Number(base)]);return null;}
 let best;
 for(let j of [0,2,4]){
  const m=Math.floor((b[j]+b[j+1])/2);if(!(b[j]<m&&m<b[j+1]))continue;
  const l=b.slice(),r=b.slice();l[j+1]=m;r[j]=m;
  const x=score(l),y=score(r),obj=3n*(x>y?x:y)+x+y;
  if(!best||obj<best.obj)best={j,m,l,r,obj};
 }
 if(!best){fail++;return null;}
 return [best.j,best.m,rec(best.l,d-1),rec(best.r,d-1)];
}
for(let b=bMin;b<bMax;b*=2){
 const init=[0,pCap,b,2*b,32768,2*b*512];roots.push([init,rec(init,29)]);
 if(nodes>50000)break;
}
return {leaves,skips,nodes,fail,worst:[String(worst),String(base)],errors,roots:fail?null:roots};
};
const lowAudit=(cfg)=>{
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

const W=256n,lim=32n,Tp=M,rates=new Map();
function logRatio(a,b){if(a>=b)return bracket(a,b);const [u,v]=bracket(b,a);return[-v,-u];}
function KL(p,A,B){
 const key=[p,A,B].join();if(rates.has(key))return rates.get(key);
 const X=BigInt(p),L=A?logRatio(A,B):[0n,0n];
 let a,b,d;
 if(X===0n){a=(B-A)*T+A*L[0];b=(B-A)*T+A*L[1];d=B;}
 else {
  const C=Tp*B-X*A;const R=logRatio(C,(Tp-X)*B);
  a=X*A*L[0]+C*R[0];b=X*A*L[1]+C*R[1];d=X*B;
 }
 d*=2n**30n;const val=[a>0n?a/d:0n,up(b,d)];rates.set(key,val);return val;
}
const weights=[S];let factorial=1n,expPow=1n,unitPow=1n;
for(let k=1n;k<=2048n;k++){
 factorial*=k;expPow*=e[1024];unitPow*=T;
 weights.push(up(S*k**k*expPow,factorial*unitPow));
}
let count=0,skips=0,bad=0,worst=0n,volume=0n;const errors=[],base=S**4n;
if(cfg.roots.length!==7)throw Error("root count");
for(let j=0;j<cfg.roots.length;j++){
 const [root,tree]=cfg.roots[j],a=128*2**j;
 if(root.join()!==[0,Q/64,a,2*a,32768,1024*a].join())throw Error("root");
 const todo=[[root,tree]];
 while(todo.length){
  const [b,t]=todo.pop();
  if(t.length===4){const[d,c,m,n]=t;if(![0,2,4].includes(d)||!(b[d]<c&&c<b[d+1]))throw Error("split");
   const l=b.slice(),h=b.slice();l[d+1]=c;h[d]=c;todo.push([l,m],[h,n]);continue;}
  if(t.length!==1)throw Error("node");
  const [p0,p1,b0,b1,l,u]=b;
  volume+=BigInt(p1-p0)*BigInt(b1-b0)*BigInt(u-l);
  if(t[0]===0){if(l<=512*b1)throw Error("nonempty skip");skips++;continue;}
  if(t[0]!==1)throw Error("leaf");
  const L=BigInt(l),U=BigInt(Math.min(u,512*b1)),P=BigInt(p1),d=BigInt(b0),f=BigInt(b1);
  let sum=0n;
  for(let k=0;k<=Number(lim*f/W);k++){
   const x=BigInt(k)*W,y=x<lim*d?x:lim*d;
   const m=KL(p1,x,f)[1],n=KL(p1,y,d)[1];
   const high=m>n?m:n;
   const low=x>f?KL(p0,x,f)[0]:y<d?KL(p0,y,d)[0]:0n;
   const j=sqrtCeilScaled(Tp*d,Tp*d-P*y);
   sum+=weights[k]*j*band(L*low,U*high);
  }
  const val=2n*sqrtCeilScaled(U*W,A*d)*sum;
  if(100000n*val>138610n*base){bad++;if(errors.length<8)errors.push([b,String(val)]);}
  if(val>worst)worst=val;count++;
 }
}
return {count,skips,bad,worst:String(worst),scale:String(base),volume:String(volume),errors};
};
const v=n2Gen(64,2048,8192,2,65053);
if(v.counter.fail||v.counter.leaves!==2056||!v.roots)throw Error("n2 generation");
const c=n2Audit({N:2048,Q:8192,mass:64,target:65053,roots:v.roots});
if(c.bad||c.roots!==1||c.leaves!==2056||c.worst!=="24971384023154688")throw Error("n2 replay");
console.log("n2",JSON.stringify(c));
const f=n3Gen(64,2048,2048,512,65053);
if(f.counter.fail||f.counter.leaves!==104665||!f.roots)throw Error("finite generation");
const b=n3Audit({N:2048,Q:2048,mass:64,target:65053,roots:f.roots});
if(b.bad||b.roots!==510||b.leaves!==104665||b.worst!=="24971448547626784"||b.tileArea!=="23591780352")throw Error("finite replay");
console.log("finite",JSON.stringify(b));
const i=lowGen(64,2048,65536,29,65053);
if(i.fail||i.leaves!==728||i.skips!==25||!i.roots)throw Error("compact generation");
const j=lowAudit({N:2048,Q:65536,mass:64,target:65053,roots:i.roots});
if(j.bad||j.count!==728||j.skips!==25||j.worst!=="6545395870298891471548"||j.volume!=="93273804767232")throw Error("compact replay");
console.log("compact",JSON.stringify(j));
```
