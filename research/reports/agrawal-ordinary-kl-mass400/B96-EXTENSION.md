# Ordinary binomial KL at minority mean at least 96

This extends the [B128 draft](B128-EXTENSION.md): for B=n min(p,1−p)≥96, the written ordinary binomial KL inequality 2a^(3/2) M′(1−a)≤2 log 2 holds for 0<a≤1, leading to the same coefficient in the MGF bound by integration. The written analytic argument still needs independent proof review and Lean verification. The signed 2/e dependency keeps the Lean gap n=385–1023. No all-parameter result, no resolution of Agrawal IV.1, and no priority claim.

The normalized tilt is τ=aB. By symmetry take p≤1/2. Retain the B128 geometric and variation lemmas. Widen the joint (two-sign) interval to τ∈[3/2,8], with total at most 1.385; outside it, use outward .65053 and signed inward 2/e. Both totals are strictly under 2 log 2. The compact cover now ends at τ=84.

## Analytic high-tilt branch, τ≥84

Use the Poisson comparison in the B256 draft for the near integral, at q/p≥1/2. Its squared Jacobian is at most (1−log 2)/(log 2)²<.64, using log 2>.693. The factor `2 sqrt(2/π) ∫ u² exp(−u²)du` then bounds the near continuum by sqrt(.32)<.56569. Its mesh error remains <.76/sqrt(B), by the original positive variation bound. Since a≤1, τ≥84 itself implies B≥84.

For the far terms k≤ceil(B/2), q/p≤.512. Poisson KL rate per B is ≥.488−.512·.67>.14, by exp(.67)>125/64. In this range J≤1.2 and sqrt(ceil(B/2)/B)<.72, so the derivation in the original draft bounds all far terms including the endpoint by 2 sqrtτ h(.14τ). This decreases on τ≥84. At 84 use sqrt84<9.17 and exp(11.76)>120,000, which gives <.0018. Both exponential inequalities follow by positive Taylor sums through degrees 5 and 17 respectively. Since sqrt84>9.16, the exact comparison .56569+.76/9.16+.0018<.65053 closes high tilt.

## Paired branch: changes relative to B128

For p≥1/16, use the same reflected inward bound on each outward rectangle and update just the first lower-half atom to 26/B³, since 2τ^(3/2)/sqrtπ<26 for τ≤8. The remaining mesh and endpoint estimates use the actual τ endpoints of the box.

For p≤1/16, the same compact inward integral over t∈[1,3] has upper .610 on the widened interval. The positive mesh charge is <1.70/B (J≤1.52, τ≤8), and the first atom is <26/B³. Outside t≤3 but q≤1/2 the Poisson bound gives z=τD(q||p)/p≥(7/4)k/B. Using h(z)≤exp(−z/2), Stirling prefactor <1.07/B and geometric reciprocal gap ≤16B/7 gives charge <2.45 exp(−7.875). For q≥1/2 outside that compact interval, z≥.75/p≥12, hence h(z)≤exp(−.75z) by exp(3)>12 and monotonicity. The total fitted prefactor ≤4+4sqrt(8/p) gives a product decreasing in 1/p≥16, bounded at 16 by 50 exp(−9). Positive Taylor sums through degrees 15 and 16 give exp(7.875)>2,600 and exp(9)>8,000; the total tail is <.008. Thus the independent checker uses small-p correction .618+1.70/B+26/B³.

## Reproduction

Save the one JavaScript block below as `replay-b96.cjs` and run it with Node. The embedded scripts regenerate 20,519 compact outward/joint rectangles and seven small-p inward continuum rectangles, then check them with separate rounding arithmetic. The checker evaluates the whole-grid bound and the split bound independently. It checks exact arithmetic and geometric coverage; it verifies neither the analytic lemmas nor the whole conjecture in Lean.

```javascript
"use strict";
const jointGen=(mass,N,Q=256,depth=20,target=650)=>{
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
 const paired=l>=3n*AD/2n&&u<=8n*AD&&p0>=Q/16;
 const r=[z,K,paired?jointIn(b):0n];scores.set(key,r);return r;
}
let n=0,good=0,bad=0,worst=0n,errors=[];
function split(b,d){
 const [z,k,joint]=evalBox(b);n++;
 const central=b[2]>=3*65536&&b[3]<=8*131072;
 const small=central&&b[1]<=Q/16;
 const extra=small?ceil(61800n*den,100000n)+ceil(170n*den,100n*bb)+ceil(26n*den,bb**3n):joint;
 const bound=central?138500:target;
 if(100000n*(z+extra)<=BigInt(bound)*den){good++;if(z>worst)worst=z;return [k];}
 if(d<=0||n>=60000){bad++;if(errors.length<6)errors.push([b,Number(z+extra)/Number(den)]);return null;}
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
const axis=[0,Q/2,0,84*131072];
 const two=3*65536,five=8*131072,pCut=Q/16;
 const tree=[0,pCut,[2,two,split([0,pCut,0,two],depth),[2,five,split([0,pCut,two,five],depth),split([0,pCut,five,axis[3]],depth)]],split([pCut,axis[1],0,axis[3]],depth)];
return {mass,N,Q,target,n,good,bad,worst:[String(worst),String(den)],errors,tree:bad?null:tree};
};
const jointAudit=(cfg)=>{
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

const todo=[[[0,Q/2,0,84*131072],tree]],den=BigInt(N)*S**4n;let count=0,fail=0,worst=0n,area=0n;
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
const delta=2n*sqrtCeilScaled(1n,B), whole=delta*(w-b[N][2]*low(lo*a[0][0],hi*b[0][1]));
 const split=delta*((2n*b[k][2]-S)*tail(lo*a[k][0])-b[k][2]*low(lo*a[0][0],hi*b[0][1]))
 +up(2n*S*n,denHigh>denLow?denHigh:denLow)*(w-b[N][2]*low(lo*a[k][0],hi*b[k][1]));
 const mesh=whole<split?whole:split;
 const end=2n*sqrtCeilScaled(hi,B*A)*tail(lo*a[0][0])*n*S*S;
 let val=sqrtCeilScaled(100n*hi,157n*A)*(2n*S*integ+n*mesh)+end;
 let cap=BigInt(target);
 if(l>=3*65536&&h<=8*131072){
 cap=138500n;
 val+=p1<=Q/16?up(61800n*den,100000n)+up(170n*den,100n*B)+up(26n*den,B**3n):inward(p0,p1,lo,hi,n);
 }
 worst=val>worst?val:worst;count++;fail+=100000n*val>cap*den?1:0;area+=BigInt(p1-p0)*BigInt(h-l);
}
return {count,fail,area:String(area),worst:[String(worst),String(den)],ln2:ln2.map(String),expTick:String(ep),rows:points.size,arcRows:arcRows.size};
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
const tree=split([0,Q/16,3*65536,8*131072],depth);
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
const todo=[[[0,Q/16,3*65536,8*131072],tree]],den=BigInt(N)*S**4n;let count=0,fail=0,worst=0n,area=0n;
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
for(const [name,g,a,args,count,max,area] of [
 ["joint",jointGen,jointAudit,[96,2048,2048,27,65053],20519,"13394236450360041626650701","11274289152"],
 ["small",smallGen,smallAudit,[96,768,512,23,6100],7,"2186970916902295170973696","27262976"]]){
 const b=g(...args);
 if(b.bad!==0||b.good!==count||!b.tree) throw Error("generation "+name);
 const x=a(b);
 if(x.count!==count||x.fail!==0||x.worst[0]!==max||x.area!==area) throw Error("replay "+name);
 console.log(name,JSON.stringify(x));
}
```
