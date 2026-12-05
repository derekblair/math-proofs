# Ordinary binomial KL bound at minority mean at least 400

Written + exact-replay (not Lean) route for derivative 2a^{3/2} M′(1−a)≤2 log 2 when B=n min(p,1−p)≥400, 0<a≤1. By symmetry p≤1/2; τ=aB. For τ≥128 use earlier explicit high-tilt outward proof with B≥400, plus signed inward 2/e (written proof; kernel check incomplete). For τ≤128 use outward boxes and pair caps: outside central [2,5] or for p≥1/4, .65053 + 2/e <2 log2; central p≤1/8, outward .750 + inward .634 =1.384; central 1/8≤p≤1/4, outward .770 + inward .615=1.385. Research draft. The analytic reduction has not been independently reviewed or checked in Lean.

Outward cover N=3072, Q=2048, depth27, with fixed splits at p=1/8 and 1/4, τ=2 and 5 for both paired bands. B≥400 3,275 generated leaves, all independently replayed, exact max 10851917400139046941753344 / 14507109835375550096474112 (mixed budgets; not an unconditional .65053). Domain tile area 17,179,869,184. B512 also passes 884 generated boxes (not separately needed). For low inward p≤1/8 use previous six independently passed leaves + .620+3.58/400+.0043=.63325<.634 (see below).

Middle inward p∈[1/8,1/4], τ∈[2,5]. Instead of near q/p normalization past the singularity q=1, split at q=1/2 and use t=sqrt(2 min(q,1−q)) separately on each half of the integral, restriction q≥p. J=(1−t²/2)^−1/2≤sqrt2. Combined factor 2 sqrt(σ/π) where σ=a n=τ/p, integrate J h(τ D(q||p)/p) dt on each half. On q≥p, D(q||p) increases with q and D(q||p)/p decreases with p (∂_p D≤0, D≥0). For a p box side cell, omit if upper q<p_L, otherwise use lower rate zero if lower q<p_U. Reflect opposite q endpoints in high half. Enclose each weight by right endpoint. Continuum cap .600: N=768, Q=512, 96 leaves, all independently exact verified; max 2173462788271942417776640 / 3626777458843887524118528. The strict signed mean term has h(0)=0.

Discretization, use the physical unnormalized mesh x=sqrt(min(q,1−q)) and prefactor 2 sqrt(2σ/π). Lower half q≤1/2 has x≥sqrt p from second atom onward, so Δ≤1/(2 n sqrt p). Using positive variation ≤(2sqrt2−1)/e<.673, the error ≤sqrt(2τ/π)·.673/B<1.21/B. The first atom k=ceil(np) costs <1/B by Stirling at τ≤5 and J≤sqrt2. Upper half q>1/2 uses reflected count n−k, keep q=1 endpoint outside. For variation at x≥1/4, any intersecting cell has x_right≥1/4 and x_left≥1/4−1/sqrt n, hence Δ≤1/[n(1/2−1/sqrt n)]≤(9/4)/n since n≥1600. Prefactor/n≤2sqrt(2τp/π)/B<1.785/B, so upper-half high-region error <2.71/B. For x≤1/4, rate z=τ D(q||p)/p≥8.4 from q≥15/16, D≥q log(1/p)−H(q), log4>1.38 and H(q)≤(1+ln16)/16<.2375. Hence h(z)≤8.4 exp(−8.4)<.0021 (12 positive e^8.4 series terms plus constant exceed 4000). Use variation ≤(2sqrt(16/15)−1)·.0021, spacing ≤1/sqrt n, combined contribution <.0082/sqrt B. Endpoint q=1 rate z≥8 log 4>11, so 2sqrt a h(z)<.001/sqrt B by e^11>55000 (exact series through degree16) and 2sqrt5<4.5. Sum .600+4.92/B+.0092/sqrt B≤.61276 for B≥400, below .615. Use no unapproved imported material. The independent replays check arithmetic, not this analytic derivation.

## Normalization and dependency

Let `D_k = n KL(k/n || p)` and `M(s) = E[exp(s D_X)]` for `X ~ Bin(n,p)`. For `0 < a ≤ 1`, the scaled derivative `2 a^(3/2) M′(1−a)` is `2 sqrt(a) sum_k m_k h(a D_k)`, where `h(z) = z exp(−z)` and `m_k = Pr_{k/n}[X=k]`. Split exactly at k=np, whose term is zero. Integrating yields `M(s) ≤ 1+2 log(2)((1−s)^(-1/2)−1)` for `0 ≤ s < 1` in this same B≥400 range. No optimality within the restricted range is claimed. The unrestricted coefficient must be at least 2 log 2 by the derivative at zero for n=1, p=1/2.

Uses the signed 2/e bound from the [pinned written proof](https://github.com/derekblair/math-proofs/blob/64af3491f3ead6f354752da01836d180072a6b3c/research/reports/agrawal-one-sided-excess/sparse/DERIVATIVE-SHARP-FULL.md). That dependency is not fully kernel checked: within the needed n≥800, the Lean gap is 800≤n≤1023. This draft does not resolve Agrawal IV.1 or assert publication priority. For the numeric sums, 2/e+.65053<2 log 2 follows from rational lower bounds using terms 0–11 of the series for e and 2 atanh(1/3); the other two sums are smaller.

## One-sided mesh lemma

For the outward normalized grid t=sqrt(k/B), put J(t)=(1−p t²)^−1/2 and g(t)=h(τ K_p(t)), where K_p(t)=D(pt²||p)/p for single-trial KL D(q||p). K_p decreases; thus g is unimodal. For each cell, the error of right-endpoint sampling is at most the length times positive variation, by integrating f(b)−f(x)≤V^+(f;[a,b]). For each interval [a,b], bound 0≤g≤M and g(a)≥L. Telescoping the identity J(y)g(y)−J(x)g(x)=J(y)(g(y)−g(x))+g(x)(J(y)−J(x)) gives V^+(Jg) ≤ J(b)V^+(g)+M(J(b)−J(a)). By unimodality V^+(g)≤M−g(a). With J(a)≥1 and an upper J_b≥J(b), get V^+(Jg)≤(2J_b−1)M−J_b L. This adds an endpoint subtraction missing from old mesh (for p near zero and midrange τ this is material). Positive variation is additive at a pivot u: charge its low-region part at max original spacing 1/sqrt(B), and its high-region part at max spacing over cells meeting [u,1]. The latter uses the min of 1/(B0u) and 1/(2B0u−ceil(sqrt(B0))) when denominator positive, since right endpoint ≥u and preceding left endpoint ≥u−1/sqrt(B). The crossing cell can be paid by splitting its variation at u with same cell length, not by splitting its sampling error arbitrarily. Include outer factor 2 from the Stirling cell inequality. Remaining fractional tail up to 1 has nonnegative integral so can safely enlarge the comparison integral. If last grid node is at 1, corresponding rate is zero. 

For the compact outward rectangle, the integral and mesh error have overall factor 2 sqrt(2τ/π), with a separate endpoint atom 2 sqrt(a) h(τ K_p(0)). Here K_p(t)=∫_(t²)^1 (y−t²)/(y(1−py)) dy, proving monotonicity in p and t. The mesh bound takes the better of the universal and local tail spacing using the recorded cut. The lower exponential bounds in the subtraction are from directed floor recurrence using exp(−1/1024)≥1023/1024; the verifier instead uses a cubic Taylor lower anchor.

## High tilt τ≥128

Let p≤1/2, B=np, t=sqrt(k/B), τ=aB, 0≤a≤1, q=pt² and K=D(q||p)/p. Stirling bound for k≥1 gives fitted mass ≤ J(t)/sqrt(2πk). In the outward quantity 2 sqrt(a) times sum of fitted masses multiplied by h(τK), all k≤ceil(B/2) are far, including k=0 pure endpoint; t²≤1/2+1/B≤.503. K≥1−t²+t² log(t²) ≥ .497−.503·.7>.13 by its monotonicity and log2<.7. Tail h decreasing for rate>1. Far interior fits sum bound sum_{k=1}^m 1/sqrt(k)≤2sqrt(m) for m=ceil(B/2), J≤6/5 and sqrt(m/B)≤.71. Adding the endpoint k=0 (fitted mass 1), far coefficient ≤2 sqrt(τ) h(.13τ) for B≥400, since 2*sqrt(2/π)*.71*1.2+2/sqrt(400)<2. As sqrt(τ) h(.13τ) decreases for τ≥128, exp(416/25)>10^7 gives far <.00004.

Near k>ceil(B/2) use right square-root grid cells with left endpoint≥1/sqrt(2); their max spacing ≤1/(sqrt(2) B). Corresponding Stirling factor gives 2 sqrt(2τ/π) times the right sum of J h; use 1/sqrt(k)≤2(sqrt(k)−sqrt(k−1)). The positive-variation bound V^+(J h)≤(2sqrt(2)−1)/e gives discretization error ≤2(2sqrt(2)−1)/(e sqrt(π B))<.76/sqrt(B), using τ≤B. Exact algebra constants can use sqrt2<1.41422, sqrtπ>1.7724, e>2.718. Partial end segment integral nonnegative.

Near integral over t²≥1/2: let c(x)=1/[x(1−x)], A=∫_q^p c(x)dx, m=(p+q)/2. Then D=∫_q^p (x−q)c(x)dx≤(p−q)A/2 because c decreases for x≤p≤1/2 (pair x with p+q−x). A≥(p−q)c(m) by Jensen because c=1/x+1/(1−x) convex. Hence q(1−q)A≥(2/3)(p−q) because q/m≥2/3 and (1−q)/(1−m)≥1. For s=sqrt(K), direct derivative yields (J/(−ds/dt))² = D/[q(1−q)A²]≤3/4. Substitute s in the integral; 2 sqrt(2τ/π)∫ J h(τK)dt ≤ 2 sqrt(2/π) sqrt(3/4)∫_0^∞ z²e^(−z²)dz = sqrt(3/8). At B≥400, total <.61238+.76/20+.00004<.65053. The change of variables uses the bound away from q=p and extends to that endpoint by a limit. No priority/publicity claim.

## Small-p inward paired sector

On p≤1/8, t=sqrt(k/B)∈[1,5/2], the exact normalized inward rate is K_p(t)=∫_1^{t²}(t²−y)/(y(1−py))dy, increasing in p and t. This is bounded using the two endpoint rows and right Jacobian. The replay below gives continuum ≤.620. In compact t≤5/2, J≤sqrt(32/7)<2.14, first atom <1.41/B and near right mesh <2.17/B by the same formulas, sum <3.58/B. For middle tail q≤1/2, t>5/2, K≥.8k/B (log(25/4)>1.8), so z≥1.6k/B≥10 and h(z)≤exp(−3z/4), since 10 exp(−2.5)<1 (first five exact e^2.5 terms exceed 10). Geometric Stirling bound ≤1.7 exp(−7.5)<.001 (positive e^7.5 terms through degree12 exceed 1,700). Far q≥1/2 and t>5/2 for p≥1/16: z≥12 from Poisson K≥1+.8t², aggregate prefactor <40, so contribution ≤480 exp(−12)<.0032 (e^12>150,000 verified earlier). For p≤1/16, the rate in the far range q≥1/2 is z≥1/p≥16. Since h(z)≤exp(−3z/4) there and (4+4 sqrt(5/p)) exp(−.75/p) decreases in 1/p≥16, the far term is below 40 exp(−12). Thus both tails <.0043, combined inward ≤.620+3.58/B+.0043<.632 when B≥512. At B≥400 use .634 instead. Paired .634+.75<2 log2.

## Reproduction

Save the single JavaScript block below as `replay.cjs` and run `node replay.cjs`. It regenerates the three deterministic interval trees and checks every leaf independently. The independent implementation uses a separate directed log enclosure with explicit atanh remainder, cubic exponential anchors, and exact ceiling square roots. It checks arithmetic and interval coverage, not the analytic reduction. No Lean claim, no merge request.

```javascript
"use strict";
const outwardGen=(mass,N,Q=256,depth=20,target=650)=>{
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
 const bound=central&&b[1]<=Q/8?75000:central&&b[0]>=Q/8&&b[1]<=Q/4?77000:target;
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
const outwardAudit=(cfg)=>{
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
 const bound=central&&p1<=Q/8?75000:central&&p0>=Q/8&&p1<=Q/4?77000:target;
 fail+=100000n*val>BigInt(bound)*den?1:0;area+=BigInt(p1-p0)*BigInt(h-l);
}
return {count,fail,area:String(area),worst:[String(worst),String(den)],ln2:ln2.map(String),expTick:String(ep),rows:points.size};
};
const inwardSmallGen=(mass,N,Q=256,depth=20,target=650)=>{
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
 for(let k=nn;k<=5n*nn/2n;k++){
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
 let sum=0n;for(let k=0;k<3*N/2;k++)sum+=band(l*a.lo[k],u*v.hi[k+1])*v.j[k+1];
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
const tree=split([0,Q/8,2*131072,5*131072],depth);
return {mass,N,Q,target,n,good,bad,worst:[String(worst),String(den)],errors,tree:bad?null:tree};
};
const inwardSmallAudit=(cfg)=>{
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
 for(let j=N;j<=5*N/2;j++){
 const x=BigInt(j)**2n, u=z*x, v=n-u,[l,h]=bracket(x,D);
 let L,H;
 if(!z){L=D*T+x*(l-T);H=D*T+x*(h-T);}
 else{const [l3,h3]=bracket(n-z*D,v); L=u*l-v*h3;H=u*h-v*l3;}
 a.push([L<0n?0n:L/nn,up(H,nn),sqrtCeilScaled(n,v)]);
 }
 points.set(p0,a);return a;
}
const todo=[[[0,Q/8,2*131072,5*131072],tree]],den=BigInt(N)*S**4n;let count=0,fail=0,worst=0n,area=0n;
while(todo.length){
 const [[p0,p1,l,h],node]=todo.pop();
 if(node.length===4){const[d,v,f,g]=node;if(d===0&&p0<v&&v<p1){todo.push([[p0,v,l,h],f],[[v,p1,l,h],g]);continue;}
 if(d===2&&l<v&&v<h){todo.push([[p0,p1,l,v],f],[[p0,p1,v,h],g]);continue;}throw Error("invalid split");}
 if(node.length!==1)throw Error("leaf parse");
 const [k]=node;if(k<1||k>N)throw Error("pivot");
 const a=row(p0),b=row(p1),lo=BigInt(l),hi=BigInt(h),n=BigInt(N);
 let integ=0n;for(let j=0;j<3*N/2;j++)integ+=band(lo*a[j][0],hi*b[j+1][1])*b[j+1][2];
 const val=sqrtCeilScaled(100n*hi,157n*A)*2n*S*integ;
 worst=val>worst?val:worst;count++;fail+=10000n*val>BigInt(target)*den?1:0;area+=BigInt(p1-p0)*BigInt(h-l);
}
return {count,fail,area:String(area),worst:[String(worst),String(den)],ln2:ln2.map(String),expTick:String(ep),rows:points.size};
};
const inwardReflectedGen=(mass,N,Q=256,depth=20,target=650)=>{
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
const tree=split([Q/8,Q/4,2*131072,5*131072],depth);
return {mass,N,Q,target,n,good,bad,worst:[String(worst),String(den)],errors,tree:bad?null:tree};
};
const inwardReflectedAudit=(cfg)=>{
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
const todo=[[[Q/8,Q/4,2*131072,5*131072],tree]],den=BigInt(N)*S**4n;let count=0,fail=0,worst=0n,area=0n;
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
const cases=[
 ["outward",outwardGen,outwardAudit,[400,3072,2048,27,65053],3275,"10851917400139046941753344"],
 ["inward-small",inwardSmallGen,inwardSmallAudit,[512,768,512,20,6200],6,"2223541673235126859857920"],
 ["inward-reflected",inwardReflectedGen,inwardReflectedAudit,[400,768,512,24,6000],96,"2173462788271942417776640"]];
for (const [name,g,verify,args,count,max] of cases) {
 const plan=g(...args);
 if(plan.bad!==0||plan.good!==count||plan.tree===null)throw Error("generation: "+name);
 const r=verify(plan);
 if(r.fail!==0||r.count!==count||r.worst[0]!==max)throw Error("replay: "+name);
 console.log(name, JSON.stringify(r));
}
```
