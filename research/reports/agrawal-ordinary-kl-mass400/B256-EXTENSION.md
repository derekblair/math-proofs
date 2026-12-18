# Ordinary KL hybrid improves to B≥256

This addendum extends the [B≥400 draft](README.md). This extension lowers to B≥256 via all p paired caps in τ∈[2,5]. Outside central band retain .65053 outward + 2/e inward. High tilt τ≥128 uses analytic refinement in the proof below, verified argument in writing only; mathematical comparison checked as diagnostics on 131,072 floating pairs with zero violations. Since τ≤B only B≥128 can even reach high tilt. Outside central σ-n lower dimension still relies on written signed #218; kernel gap intersects this range at n=512–1023. The bound here is written and computational, not Lean-verified or independently reviewed as a proof.

Central paired bands (outward, inward): p≤1/8 (.745,.640), p∈[1/8,1/4] (.765,.620), p≥1/4 (.692,.693); each sum 1.385<2 log2. For low inward previous .620 integral plus 3.58/B+.0043<.640. Mid inward previous .600 plus 4.92/B+.0092/sqrt B<.620; prior spacing 9/4n holds already n≥1024 (sufficient by B≥256 and p≤1/4). High inward reflected continuum estimate .610, N=512, Q=512, 691 exact leaves, independent replay passed; exact max 1474822266569471431802880 / 2417851639229258349412352. Outward B≥256 with N=3072, Q=2048, depth27, p thresholds [1/8,1/4], paired central cuts at τ=2,5 in all bands: 2,996 generated leaves and independent audit all green, exact max 10751625737730316478578688 / 14507109835375550096474112 (mixed caps), tile area 17,179,869,184. B300 also passed 2,334 with respective relaxed upper limits .748,.767,.700 (independent replay max 10824739885341319129038848 / same denominator), superseded.

High-p inward mesh for 1/4≤p≤1/2: same reflection split as draft #263. Lower half first atom <1/B and next cells mesh <1.21/B; here t=physical sqrt(min(q,1−q)). Upper half near t≥.17, any cell touching that region has Δ≤1/[n(.34−1/sqrt n)]<3.4/n because n≥512; normalized prefactor/n ≤2sqrt(2τp/π)/B<2.524/B and variation <.673, so error <5.78/B. For early t≤.17, write b=t²≤.0289, endpoint rate z0=τ log(1/p)/p≥4 log 2; D(1−b||p)≥(1−b) log(1/p)−H(1−b). Since H≤b(1−log b)≤.0289(1+3.55) and log2>.69, the early rate lies in [.78 z0,z0], so always >1. There g(t)=h(z(t)) is increasing. For z≥1, z(z−1) exp(−z)≤1/3: maximum at (3+sqrt5)/2∈[2.618,2.619], numerator bounded by 2.619·1.619 and exp(2.618)>13 by its first six series terms. Thus g(.17)−g(0)<(1/3)log(50/39)<1/12. With J≤1.015 and peak g≤1/e, variation <1.015/12+.015/e<.091. Error <2sqrt(10/π)·.091/sqrt B<.325/sqrt B. Endpoint q=1 term ≤(1/sqrt B)·2sqrtτ h(2τ log 2) decreasing in τ≥2; at τ=2 equals (sqrt2/2) log2 /sqrt B <.5/sqrt B. Thus all discretization and endpoint costs <7.99/B+.825/sqrt B. Add .610, which at B256 gives .6927734375<.693. Exact positive exp series verified .25 gives >50/39 through term3, 3.55 gives >10000/289 through term9 and 2.618 gives >13 through term5. No kernel or neutral proof audit yet.

## Lower high-tilt threshold in the minority mean

The following written proof improves the near high-tilt bound from sqrt(3/8) to 1/sqrt(3). Claim: for p/2≤q<p≤1/2, c(x)=1/[x(1−x)], A=∫_q^p c(x) dx and D=D(q||p), the Jacobian ratio R=D/[q(1−q)A²] is at most (e^s−1−s)/s² where s=log(p/q). This last quantity is ≤2/3 for s≤log2 (series nonnegative coefficients, increasing; use log2>.69 to certify (1−log2)/(log2)²<2/3).

Proof: put L=p−q and t=x−q. Write w=c(x)/c(q)=q(1−q)/(x(1−x)), w0=q/x and w1=w−w0=q t/(x(1−x))≥0. Then R=(∫ t w)/(∫ w)². Write A_i=∫w_i, with means μ_i=∫t w_i/A_i. Since w0(t)/w0(L−t)≤p/q≤2 when t≤L/2, each pair (t,L−t) has w0-weighted mean at least t+(L−2t)/3≥L/3. Thus μ0≥L/3. The weight w1 is proportional to t c(q+t) and c decreases because q+t≤p≤1/2. Comparing with the measure t dt gives μ1≤2L/3 via the decreasing-weight covariance inequality (expectation of t under t dt is 2L/3). Hence μ1≤2μ0, and R ≤ μ0(A0+2A1)/(A0+A1)² ≤ μ0/A0, since (1+x)²≥1+2x. Directly μ0/A0=(e^s−1−s)/s². All domain endpoints can be obtained by limits, and p=0 is degenerate.

Combined with existing near change of variables, replace near continuum sqrt(3/8) by sqrt((2/3)/2)=1/sqrt3. For B≥110 and τ≥128 the far region q/p≤.51 still has Poisson rate ≥.49−.51·.7=.133>.13, J≤1.2 and sqrt(ceil(B/2)/B)≤.72, hence previous far cost <.00004. Mesh bound unchanged <.76/sqrt B. Thus outward high tilt ≤.57736+.76/10.48+.00004<.65053, all B≥110.

## Reproduction

Save the block as `replay-b256.cjs` and run `node replay-b256.cjs`. This reruns the two new covers. Also run the original replay in [README.md](README.md) for the unchanged small-p and middle-p inward checks. The new scripts' exact computations do not establish the analytic reduction or replace Lean.

```javascript
"use strict";
const outGen=(mass,N,Q=256,depth=20,target=650)=>{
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
const ks=[...new Set([1,...Array.from({length:128},(_,i)=>Math.max(1,Math.round(N*((i+1)/128)**2)))])];
const scores=new Map(),delta=2n*root(1n,bb),den=nn*S**4n;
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
 const r=[z,K];scores.set(key,r);return r;
}
let n=0,good=0,bad=0,worst=0n,errors=[];
function split(b,d){
 const [z,k]=evalBox(b);n++;
 const central=b[2]>=2*131072&&b[3]<=5*131072;
 const bound=central&&b[1]<=Q/8?74500:central&&b[0]>=Q/8&&b[1]<=Q/4?76500:central&&b[0]>=Q/4?69200:target;
 if(100000n*z<=BigInt(bound)*den){good++;if(z>worst)worst=z;return [k];}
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
const axis=[0,Q/2,0,128*131072];
 const two=2*131072,five=5*131072,pCut=Q/8;
 const tree=[0,pCut,[2,two,split([0,pCut,0,two],depth),[2,five,split([0,pCut,two,five],depth),split([0,pCut,five,axis[3]],depth)]],split([pCut,axis[1],0,axis[3]],depth)];
return {mass,N,Q,target,n,good,bad,worst:[String(worst),String(den)],errors,tree:bad?null:tree};
};
const outAudit=(cfg)=>{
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
const todo=[[[0,Q/2,0,128*131072],tree]],den=BigInt(N)*S**4n;let count=0,fail=0,worst=0n,area=0n;
while(todo.length){
 const [[p0,p1,l,h],node]=todo.pop();
 if(node.length===4){const[d,v,f,g]=node;if(d===0&&p0<v&&v<p1){todo.push([[p0,v,l,h],f],[[v,p1,l,h],g]);continue;}
 if(d===2&&l<v&&v<h){todo.push([[p0,p1,l,v],f],[[p0,p1,v,h],g]);continue;}throw Error("invalid split");}
 if(node.length!==1)throw Error("leaf parse");
 const [k]=node;if(k<1||k>N)throw Error("pivot");
 const a=row(p0),b=row(p1),lo=BigInt(l),hi=BigInt(h),n=BigInt(N);
 let integ=0n;for(let j=0;j<N;j++)integ+=band(lo*a[j+1][0],hi*b[j][1])*b[j+1][2];
 const w=(2n*b[N][2]-S)*peak;
 let c=1n;while(c*c<B)c++;
const denLow=B*BigInt(k);
const denHigh=2n*B*BigInt(k)-c*n;
const mesh=2n*sqrtCeilScaled(1n,B)*((2n*b[k][2]-S)*tail(lo*a[k][0])-b[k][2]*low(lo*a[0][0],hi*b[0][1]))
 +up(2n*S*n,denHigh>denLow?denHigh:denLow)*(w-b[N][2]*low(lo*a[k][0],hi*b[k][1]));
 const end=2n*sqrtCeilScaled(hi,B*A)*tail(lo*a[0][0])*n*S*S;
 const val=sqrtCeilScaled(100n*hi,157n*A)*(2n*S*integ+n*mesh)+end;
 worst=val>worst?val:worst;count++;const central=l>=2*131072&&h<=5*131072;
 const bound=central&&p1<=Q/8?74500:central&&p0>=Q/8&&p1<=Q/4?76500:central&&p0>=Q/4?69200:target;
 fail+=100000n*val>BigInt(bound)*den?1:0;area+=BigInt(p1-p0)*BigInt(h-l);
}
return {count,fail,area:String(area),worst:[String(worst),String(den)],ln2:ln2.map(String),expTick:String(ep),rows:points.size};
};
const highGen=(mass,N,Q=256,depth=20,target=650)=>{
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
 const out={j,lo,hi};rows.set(p,out);return out;
}
const ks=[...new Set([1,...Array.from({length:32},(_,i)=>Math.max(1,Math.round(N*(i+1)/32)))])];
const scores=new Map(),delta=2n*root(1n,bb),den=nn*S**4n;
function evalBox(b){
 const key=b.join(':');if(scores.has(key))return scores.get(key);
 const [p0,p1,A0,A1]=b,l=BigInt(A0),u=BigInt(A1),a=row(p0),v=row(p1);
 let sum=0n;
 for(let k=0;k<N;k++)for(let i=0;i<=1;i++){
 const imin=i?k+1:k, imax=i?k:k+1;
 if(a.hi[i][imax]<0n)continue;
 const low=v.lo[i][imin]<0n?0n:v.lo[i][imin];
 sum+=band(l*low,u*a.hi[i][imax])*v.j[k+1];
 }
 const z=root(100n*u*q,314n*AD*BigInt(p0))*(2n*S*sum);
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
const tree=split([Q/4,Q/2,2*131072,5*131072],depth);
return {mass,N,Q,target,n,good,bad,worst:[String(worst),String(den)],errors,tree:bad?null:tree};
};
const highAudit=(cfg)=>{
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
 const data={rows,w};points.set(p0,data);return data;
}
const todo=[[[Q/4,Q/2,2*131072,5*131072],tree]],den=BigInt(N)*S**4n;let count=0,fail=0,worst=0n,area=0n;
while(todo.length){
 const [[p0,p1,l,h],node]=todo.pop();
 if(node.length===4){const[d,v,f,g]=node;if(d===0&&p0<v&&v<p1){todo.push([[p0,v,l,h],f],[[v,p1,l,h],g]);continue;}
 if(d===2&&l<v&&v<h){todo.push([[p0,p1,l,v],f],[[p0,p1,v,h],g]);continue;}throw Error("invalid split");}
 if(node.length!==1)throw Error("leaf parse");
 const [k]=node;if(k<1||k>N)throw Error("pivot");
 const a=row(p0),b=row(p1),lo=BigInt(l),hi=BigInt(h),n=BigInt(N);
 let integ=0n;
 for(let j=0;j<N;j++)for(let side=0;side<2;side++){
 const lower=b.rows[side][j+side],upper=a.rows[side][j+1-side];
 if(upper==null)continue;
 integ+=band(lo*(lower?.[0]??0n),hi*upper[1])*b.w[j+1];
 }
 const val=2n*S*sqrtCeilScaled(100n*hi*M,314n*A*BigInt(p0))*integ;
 worst=val>worst?val:worst;count++;fail+=10000n*val>BigInt(target)*den?1:0;area+=BigInt(p1-p0)*BigInt(h-l);
}
return {count,fail,area:String(area),worst:[String(worst),String(den)],ln2:ln2.map(String),expTick:String(ep),rows:points.size};
};
const tests=[
 ["outward",outGen,outAudit,[256,3072,2048,27,65053],2996,"10751625737730316478578688"],
 ["inward-high",highGen,highAudit,[256,512,512,22,6100],691,"1474822266569471431802880"]];
for(const [name,g,v,args,leaves,numer] of tests){
 const d=g(...args);
 if(!d.tree||d.bad!==0||d.good!==leaves)throw Error("generate "+name);
 const r=v(d);
 if(r.fail!==0||r.count!==leaves||r.worst[0]!==numer)throw Error("verify "+name);
 console.log(name, JSON.stringify(r));
}
```
