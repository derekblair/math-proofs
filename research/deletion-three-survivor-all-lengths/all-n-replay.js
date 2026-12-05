// Single standalone replay for finite binary three-survivor capacity at every length (Node 18+).
(function(console){
// Exact fixed-three row-hull certificate, n=4..35; no bit-word encodings.

"use strict";
// Number counts are exact integers below 2^53; log and residual proofs use BigInt.
const F=1n<<44n;
function logFloor(v,d) {
 if(v<d||v>2n*d)throw Error("range");
 const t=(v-d)*F/(v+d), r=t*t/F;
 let power=t, s=0n;
 for(let k=0;k<16;k++){s+=power/BigInt(2*k+1);power=power*r/F;}
 return 2n*s;
}
const ln2=logFloor(2n,1n);
function log2Bounds(n) {
 let e=0n,d=1n,x=BigInt(n);
 while(x>=2n*d){d*=2n;e++;}
 const q=logFloor(x,d), upper=q+200n;
 return [e*F+q*F/(ln2+200n),e*F+(upper*F+ln2-1n)/ln2];
}
const C2=n=>n*(n-1)/2;
const C3=n=>n*(n-1)*(n-2)/6;
function mixed(r){return r.slice(1,7).reduce((a,b)=>a+b,0);}
function momentCounts(j,l,A,B,C){
 return [C3(l),(B-A)/2,l*A-B,j*A-C,(B+(1-2*l)*A+j*l*(l-1))/2,2*C-(j+1)*A,l*C2(j)-C+A,C3(j)];
}
function gcd(a,b){while(b){const z=a%b;a=b;b=z;}return a;}
function slopes(j,l){
 const d=new Map([["0/1",[0,1]]]);
 for(let i=1;i<j;i++)for(let k=1;k<l;k++){
  const g=gcd(i,k),a=k/g,b=i/g;d.set(a+"/"+b,[a,b]);
 }
 const t=[...d.values()].sort((x,y)=>x[0]*y[1]-y[0]*x[1]),out=[];
 for(let i=1;i<t.length;i++)out.push([t[i-1][0]+t[i][0],t[i-1][1]+t[i][1]]);
 const tail=t.at(-1);out.push([tail[0]+tail[1],tail[1]]);return out;
}
function hullRows(n,onrow){
 let ctr={slopes:0,cells:0,distinct:0};
 for(let j=0;j<=Math.floor(n/2);j++){
  const l=n-j,seen=new Set();
  const emit=(A,B,C)=>{
   ctr.cells++;
   const k=A+"/"+B+"/"+C;if(seen.has(k))return;seen.add(k);ctr.distinct++;
   onrow(momentCounts(j,l,A,B,C));
  };
  if(j===0){emit(0,0,0);continue}
  for(let u=0;u<=l;u++)emit(j*u,j*u*u,(j*(j+1)/2)*u); // constants
  for(let k=0;k<=j;k++){const z=j-k;emit(z*l,z*l*l,(j*(j+1)/2-k*(k+1)/2)*l);} // jumps at i=k+1
  for(const [a,b] of slopes(j,l)){
   ctr.slopes++;const h=[];
   for(let i=1;i<=j;i++)for(let k=0;k<l;k++)h.push([(2*k+1)*b-2*i*a,i,k]);
   h.sort((x,y)=>x[0]-y[0]);
   let A=0,B=0,C=0;emit(A,B,C);
   for(let k=0;k<h.length;k++){
    if(k&&h[k-1][0]===h[k][0])throw Error("nongeneric slope");
    const [_,i,z]=h[k];A++;B+=2*z+1;C+=i;emit(A,B,C);
   }
  }
 }
 return ctr;
}
function quickHullCert(n){
 const N=C3(n),[ra,rb,lengths]=runWitness(n),LN=log2Bounds(N);
 const SA=mixed(ra),SB=mixed(rb),MB=rb[2]+rb[5];
 const cache=[null], es=[[0n,0n]], factors=[[],[]];
 for(let i=1;i<=N;i++){
  const x=log2Bounds(i);cache[i]=x;
  es[i]=[BigInt(i)*x[0],BigInt(i)*x[1]];
 }
 function h(r){
  let a=BigInt(N)*LN[0],b=BigInt(N)*LN[1];
  for(const v of r){a-=es[v][1];b-=es[v][0];}
  return [a,b]
 }
 function f(n){
  if(factors[n]!==undefined)return factors[n];
  const r=[];let x=n;
  for(let i=2;i*i<=x;i++){
   let e=0;while(x%i===0){e++;x/=i;}
   if(e)r.push([i,e]);
  }
  if(x>1)r.push([x,1]);
  return factors[n]=r;
 }
 const ha=h(ra),hb=h(rb);
 function decide(rows, coeffs, const2=0){
  let lo=BigInt(const2)*F,hi=lo;
  for(let i=0;i<rows.length;i++){
   const a=BigInt(coeffs[i]);
   lo+=a*rows[i][1][+(a<0)];hi+=a*rows[i][1][+(a>0)];
  }
  if(lo>0n)return 1;if(hi<0n)return -1;
  const u=new Map([[2,BigInt(const2)]]);
  for(let i=0;i<rows.length;i++){
   const a=BigInt(coeffs[i]),r=rows[i][0];
   for(const [p,e] of f(N))u.set(p,(u.get(p)||0n)+a*BigInt(e*N));
   for(const v of r)for(const [p,e] of f(v))u.set(p,(u.get(p)||0n)-a*BigInt(e*v));
  }
  if([...u.values()].some(e=>e!==0n))throw Error("interval overlap at nonzero vector");
  return 0;
 }
 if(decide([[ra,ha]],[1],-SA)<0||decide([[ra,ha],[rb,hb]],[-SB,SA],-SA*MB)<0)
  throw Error("R or L < 1");
 if(3*MB<SB)throw Error("side witness hypot");
 const X=N*(SA-SB)+MB*(N-SA);
 if(4*SA*MB-4*MB*(N-SA)-Math.max(0,X)<=0)throw Error("nonpositive constant prior");
 let ties=0,checked=0;
 const stats=hullRows(n,r=>{
  if(r.some(x=>!Number.isSafeInteger(x)||x<0)||r.reduce((a,b)=>a+b)!==N)throw Error("invalid row");
  const S=mixed(r),M=r[2]+r[5];
  const k=decide([[r,h(r)],[ra,ha],[rb,hb]],[SA*MB,M*SB-MB*S,-M*SA]);
  if(k<0)throw Error("exact negative "+n+" "+r);
  if(k===0)ties++;
  checked++;
 });
 return {n,checked,ties,...stats};
}

function runWitness(n){
 const j=Math.floor(n/2);
 let x=Math.floor(n/3),y=Math.floor((n+1)/3),z=n-x-y;
 if(n===4){x=z=1;y=2}
 if(n===5){x=z=1;y=3}
 const a=momentCounts(j,n-j,0,0,0);
 const b=momentCounts(y,n-y,x*y,x*x*y,x*y*(y+1)/2);
 return [a,b,[x,y,z]];
}

function directRows(w){
 const p=Array(8).fill(0);
 for(let i=0;i<w.length;i++)for(let j=i+1;j<w.length;j++)for(let k=j+1;k<w.length;k++)
  p[4*w[i]+2*w[j]+w[k]]++;
 return p;
}
function fullSupportCrossCheck(){
 const ctr=[0,0];let seed=5071;
 const contrasts=[];
 for(let i=0;i<8;i++)for(let sign of [-1,1])contrasts.push(Array.from({length:8},(_,j)=>sign*+(i===j)));
 for(let k=0;k<16;k++)contrasts.push(Array.from({length:8},()=>{seed=(101*seed+18013)%32749;return (seed%19)-9}));
 for(let n=4;n<=9;n++){
  const A=Array(32).fill(-Infinity),B=A.slice();
  function calc(p,r){return p.map((x,k)=>Math.max(x,contrasts[k].reduce((a,v,i)=>a+v*r[i],0)));}
  let v=A;
  const visit=(w,j)=>{
   if(w.length===n){v=calc(v,directRows(w));ctr[0]++;return;}
   visit([...w,0],j);
   if(j<n/2&&j+1<=Math.floor(n/2))visit([...w,1],j+1);
  };
  visit([],0);
  let u=B;hullRows(n,r=>{u=calc(u,r);});
  if(String(u)!==String(v))throw Error("linear-support controlled mismatch");
  ctr[1]+=32;
 }
 return ctr;
}
for(let n=4;n<=35;n++){
 const [a,b,[x,y,z]]=runWitness(n),h=Math.floor(n/2);
 const ra=directRows([...Array(h).fill(1),...Array(n-h).fill(0)]);
 const rb=directRows([...Array(x).fill(0),...Array(y).fill(1),...Array(z).fill(0)]);
 if(String(a)!==String(ra)||String(b)!==String(rb))throw Error("run witness differs from literal triple enumeration");
}
const ctr=fullSupportCrossCheck();
if(ctr[1]!==192)throw Error("control coverage");
const out=Array.from({length:32},(_,i)=>quickHullCert(i+4));
const totals=out.reduce((a,b)=>[a[0]+b.checked,a[1]+b.cells,a[2]+b.slopes,a[3]+b.ties],[0,0,0,0]);
if(String(totals)!=="875254,3230330,18483,149"||out[29].n!==33||out[29].checked!==99590)
 throw Error("replay coverage");
console.log(JSON.stringify({ctrl:ctr,totals,rows:out}));

})({log:v=>{const r=JSON.parse(v);console.log(JSON.stringify({finite3to35:r.totals, independentControls:r.ctrl}));}});

function earlyTwo(){
 const C=n=>n*(n-1)/2;
 const E=(n,j)=>{
  const u=C(n-j),v=C(j),k=j*(n-j);
  return [k,BigInt(u)**BigInt(u)*BigInt(v)**BigInt(v)*BigInt(k)**BigInt(k)];
 };
 let small=0,curv=0;
 for(let n=2;n<=7;n++){
  const [s,d]=E(n,Math.floor(n/2)),B=BigInt(C(n))**BigInt(C(n));
  for(let j=1;j<n;j++){
   const [r,e]=E(n,j);
   if(B**BigInt(r)*e**BigInt(s)>B**BigInt(s)*d**BigInt(r))throw Error("early two-survivor ratio");
   small++;
  }
  if(n>=4){
   const a=n-2,N=BigInt(C(n)),U=BigInt(C(a)),A=BigInt(a*a);
   if(N**4n*U**A>N**A)throw Error("early analytic boundary");
   curv++;
  }
 }
 if(small!==21||curv!==4||7n**21n<=2n**22n*5n**15n)throw Error("small arithmetic");
 console.log(JSON.stringify({binaryTwoSmallWeights:small,binaryTwoDerivativeBoundary:curv}));
}
earlyTwo();

// Exact finite three-survivor end-to-end face certificate for every n >= 36. Node 18+.

"use strict";
const F=2n**48n;
function fl(x,y){if(y<=0n)throw Error("den");const q=x/y;return x<0n && x%y!==0n?q-1n:q}
function ce(x,y){return -fl(-x,y)}
const rat=(a,b=1)=>{a=BigInt(a);b=BigInt(b);return [fl(a*F,b),ce(a*F,b)]};
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const neg=a=>[-a[1],-a[0]];
const sub=(a,b)=>add(a,neg(b));
const mn=a=>a.reduce((s,t)=>s<t?s:t);
const mx=a=>a.reduce((s,t)=>s>t?s:t);
const mul=(a,b)=>{const t=a.flatMap(x=>b.map(y=>x*y));return [fl(mn(t),F),ce(mx(t),F)]};
const sq=a=>{if(a[0]<=0n&&a[1]>=0n)return [0n,ce(mx(a.map(x=>x*x)),F)];const t=a.map(x=>x*x);return [fl(mn(t),F),ce(mx(t),F)]};
const div=(a,b)=>{if(b[0]<=0n)throw Error("denominator inconclusive");
  const p=a.flatMap(x=>b.map(y=>fl(x*F,y))),q=a.flatMap(x=>b.map(y=>ce(x*F,y)));
  return [mn(p),mx(q)];};
const z=rat(0),one=rat(1),two=rat(2),three=rat(3);
const sum=ar=>ar.reduce((a,b)=>add(a,b),z);
function ln_at(x,d) {
 const t=fl((x-d)*F,x+d),r=fl(t*t,F);
 let pow=t,a=0n;
 for(let i=0n;i<16n;i++){a+=fl(pow,2n*i+1n);pow=fl(pow*r,F);}
 return [2n*a,2n*a+200n];
}
const ln2=ln_at(2n,1n);
function logpoint(v){
 if(v<=0n)throw Error("cannot enclose log");
 let x=v,d=F,k=0n;
 while(x<d){x*=2n;k--;}
 while(x>=2n*d){d*=2n;k++;}
 const a=ln_at(x,d);
 return k>=0n?[a[0]+k*ln2[0],a[1]+k*ln2[1]]:[a[0]+k*ln2[1],a[1]+k*ln2[0]];
}
const ln=a=>[logpoint(a[0])[0],logpoint(a[1])[1]];
const jet=(a,b=z,c=z)=>[a,b,c];
const jsub=(a,b)=>a.map((x,i)=>sub(x,b[i]));
const jneg=a=>a.map(neg);
function jmul(a,b){return [
 mul(a[0],b[0]), add(mul(a[1],b[0]),mul(a[0],b[1])),
 sum([mul(a[2],b[0]),mul(two,mul(a[1],b[1])),mul(a[0],b[2])])
];}
const jprod=(...x)=>x.reduce(jmul);
function hyperT(t,q) {
 const b=jet(q,one),a=jsub(jet(one),b);
 const T=jet(t),T2=jet(mul(two,t)),D=mul(sub(one,t),sub(one,mul(two,t)));
 const C=[
  jprod(a,jsub(a,T),jsub(a,T2)),
  jprod(jet(three),b,a,jsub(a,T)),
  jprod(jet(three),a,b,jsub(b,T)),
  jprod(b,jsub(b,T),jsub(b,T2))
 ].map(j=>j.map(x=>div(x,D)));
 const [S,S1,S2]=jprod(jet(three),b,a).map(x=>div(x,sub(one,t)));
 const logs=C.map(x=>ln(x[0]));
 const H=neg(sum(C.map((p,i)=>mul(p[0],logs[i]))));
 const H1=neg(sum(C.map((p,i)=>mul(p[1],logs[i]))));
 const H2=neg(sum(C.map((p,i)=>add(mul(p[2],logs[i]),div(sq(p[1]),p[0])))));
 return [sub(mul(H1,S),mul(H,S1)),
      sum([mul(H2,sq(S)),neg(mul(H,mul(S2,S))),
        neg(mul(two,mul(H1,mul(S,S1)))),mul(two,mul(H,sq(S1)))])];
}
function verify(lo,hi,ord){
 const t=[0n,rat(1,36)[1]], todo=[[t,[lo,hi],0]];
 let pass=0,peak=0,boxes=0,minimum=null;
 while(todo.length){
  const [t,q,d]=todo.pop();boxes++;peak=Math.max(peak,d);
  if(d>24||boxes>100000)throw Error("not fully covered");
  let a=hyperT(t,q)[ord-1];
  const margin=ord===1?-a[1]:a[0];
  if(margin>0n){pass++;if(minimum===null||margin<minimum)minimum=margin;continue;}
  const split=(d%3!==1)?q:t;
  const m=(split[0]+split[1])/2n;
  for(const next of [[split[0],m],[m,split[1]]]) {
   if(d%3!==1)todo.push([t,next,d+1]);else todo.push([next,q,d+1]);
  }
 }
 return {ord,pass,peak,boxes,min:minimum.toString()};
}

const half=rat(1,2);
const oneThird=rat(1,3),maxT=rat(1,36)[1], topR=mul(rat(5,2),ln2), topL=mul(rat(9,2),ln2);
function e(a){
 if(a[0]<0n)throw Error("negative entropy mass");
 if(a[1]===0n)return z;
 if(a[0]===0n){const h=neg(mul([a[1],a[1]],logpoint(a[1])));return [0n,mx([h[1],rat(3,8)[1]])];}
 return neg(mul(a,ln(a)));
}
function H(p){return sum(p.map(e));}
function hbin(p){return add(e(p),e(sub(one,p)));}
function allmon(t,q){
 const l=sub(one,q), D=mul(sub(one,t),sub(one,mul(two,t)));
 function purity(x){return mul(mul(x,sub(x,t)),sub(x,mul(two,t)));}
 const p=[purity(l),mul(three,mul(mul(q,l),sub(l,t))),mul(three,mul(mul(l,q),sub(q,t))),purity(q)].map(a=>div(a,D));
 const S=div(mul(three,mul(q,l)),sub(one,t));
 return {count:p,S,Hc:H(p)};
}
function testRefs(t,npar,res){
 const qbal=sub(half,mul(rat(npar,2),t)), r=allmon(t,qbal);
 const R=div(r.Hc,r.S);
 const u=res===0?0:res===1?-1:1, q=add(oneThird,mul(rat(u,3),t)), l=sub(one,q);
 const a=mul(half,sub(l,mul(rat(+(res!==0)),t))),b=sub(l,a);
 const m=allmon(t,q),D=mul(sub(one,t),sub(one,mul(two,t)));
 const v=[
  mul(three,mul(q,mul(a,sub(a,t)))),
  mul(rat(6),mul(q,mul(a,b))),
  mul(three,mul(a,mul(q,sub(q,t)))),
  mul(three,mul(q,mul(b,sub(b,t)))),
  mul(three,mul(b,mul(q,sub(q,t))))
 ].map(x=>div(x,D));
 const p=[m.count[0],...v,m.count[3]];
 const L=div(sub(H(p),mul(R,m.S)),v[1]);
 return [R,L];
}
function certifySmall() {
 let ctr=0,maxDepth=0,pass=0;
 for(let sig=0;sig<2;sig++)for(let res=0;res<3;res++){
  const todo=[[[0n,maxT],0]];
  while(todo.length){
   const [t,d]=todo.pop();if(++ctr>10000||d>20)throw Error("reference coverage");
   const [R,L]=testRefs(t,sig,res);
   if(R[0]>=2n*ln2[1]&&R[1]<=topR[0]&&L[1]<=topL[0]){pass++;maxDepth=Math.max(maxDepth,d);continue;}
   const m=(t[0]+t[1])/2n;todo.push([[t[0],m],d+1],[[m,t[1]],d+1]);
  }
 }
 const C=mul(rat(22,25),ln2);
 const core=(t,q,entropy)=> {
  const S=div(mul(three,mul(q,sub(one,q))),sub(one,t)),D=sub(one,mul(two,t)),r=div(sub(q,t),D);
  const rr=[0,1].map(k=>{const a=allmon(t,sub(half,mul(rat(k,2),t)));return div(a.Hc,a.S)[1]});
  const rBound=[mx(rr),mx(rr)];
  return sum([div(hbin(S),S),entropy?hbin(r):z,neg(rBound),
    neg(mul(C,entropy?sub(one,r):one)),neg(mul(topL,div(q,mul(two,D))))]);
 };
 let n2=0,d2=0,pass2=0;
 const todo=[[[0n,maxT],[rat(1,20)[0],rat(1,10)[1]],0]];
 while(todo.length){
  const [t,q,d]=todo.pop();if(++n2>10000||d>20)throw Error("small duty coverage");
  const out=core(t,q,true);if(out[0]>0n){pass2++;d2=Math.max(d2,d);continue;}
  if(d%3===1){const m=(t[0]+t[1])/2n;todo.push([[t[0],m],q,d+1],[[m,t[1]],q,d+1]);}
  else{const m=(q[0]+q[1])/2n;todo.push([t,[q[0],m],d+1],[t,[m,q[1]],d+1]);}
 }
 // For q<=1/20, S<=3/20, binary ent divided by mass is decreasing; use largest costs and ignore h(r).
 const local=sub(div(hbin(rat(3,20)),rat(3,20)),
             add(topR,add(C,mul(topL,rat(9,340)))));
 if(local[0]<=0n)throw Error("tiny duty margin");
 return {ctr,maxDepth,pass,n2,d2,pass2,local:local[0].toString()};
}

function entropyPoint(v){
 if(v===0n)return [0n,0n];
 const a=logpoint(v);return [fl(-v*a[1],F),ce(-v*a[0],F)];
}
function concaveE(a){
 if(a[0]<=0n&&a[1]<=0n)return [0n,0n];
 const p=entropyPoint(mx([a[0],0n])),q=entropyPoint(mx([a[1],0n]));
 const hi=(a[0]<=rat(3,8)[1]&&a[1]>=rat(1,3)[0])?rat(3,8)[1]:mx([p[1],q[1]]);
 return [mn([p[0],q[0]]),hi];
}
function minJ(m,d,penalty){
 const V=[];
 function addPair(x,y){if(x>=m[0]&&x<=m[1]&&y>=d[0]&&y<=d[1]&&x+y<=F)V.push([x,y]);}
 for(let x of m)for(let y of d)addPair(x,y);
 for(let x of m)addPair(x,F-x);
 for(let y of d)addPair(F-y,y);
 if(!V.length)return null;
 let best=null;
 for(const [a,b] of V){
  const pp=[a,a];
  const p=mul(half,[F-a+b,F-a+b]),q=mul(half,[F-a-b,F-a-b]);
  const u=add(entropyPoint(a),add(concaveE(p),concaveE(q)));
  const lo=sub(u,mul(pp,[penalty,penalty]))[0];
  if(best===null||lo<best)best=lo;
 }
 return best;
}
const ADq=rat(1,10)[0], BDq=rat(1,2)[1];
const Dloc=rat(2,5)[0],Mloc=rat(1,20)[0],Mbig=rat(1,4)[1],Msmall=rat(1,32)[0];
const logCache=new Map();
const logpointInitial=logpoint;
logpoint=function(v){
 if(logCache.has(v))return logCache.get(v);
 const ans=logpointInitial(v);
 if(logCache.size<300000)logCache.set(v,ans);
 return ans;
};
const edges=["zero","varmax","small","low","high","quad"];
function makeFixed(face,t,q,d,m) {
 const l=sub(one,q),qm=sub(q,t),lm=sub(l,t);
 const cl=div(lm,l),cj=div(qm,q),aj=div(mul(rat(3,2),qm),add(q,t)),al=div(mul(rat(3,2),lm),add(l,t)),
 K=mul(half,sub(one,sq(d)));
 let fix=[z,sub(one,d),rat(1,32),rat(1,20),rat(1,4),face[1]===0?
    div(sub(K,mul(aj,sq(m))),cl):div(sub(K,mul(al,sq(m))),cj)][edges.indexOf(face[0])];
 if(fix[0]>F||fix[1]<0n)return null;
 fix=[mx([fix[0],0n]),mn([fix[1],F])];
 let x=face[1]===0?fix:m,y=face[1]===1?fix:m;
 x=[x[0],mn([x[1],F-d[0],div(sub(K,mul(aj,sq([y[0],y[0]]))),cl)[1]])];
 y=[y[0],mn([y[1],F-d[0],div(sub(K,mul(al,sq([x[0],x[0]]))),cj)[1]])];
 if(x[0]>x[1]||y[0]>y[1])return null;
 return [x,y];
}
function faceVerify(kind,axis,limit) {
 const face=[kind,axis],todo=[[[0n,maxT],[ADq,BDq],[0n,F],[0n,rat(axis===0?3:11,axis===0?4:20)[1]],0]];
 let count=0,peak=0,skip=[0,0,0],memo=0;
 while(todo.length){
  const [t,q,d,m,r]=todo.pop();if(++count>limit||r>65)
   return {face,count,peak,skip,remain:todo.length,fail:[t,q,d,m].map(a=>a.map(x=>Number(x)/Number(F))),r};
  peak=Math.max(peak,r);
  const val=makeFixed(face,t,q,d,m);
  if(val===null){skip[0]++;continue;}
  const [x,y]=val;
  if(x[1]<Msmall&&y[1]<Msmall||
     d[1]<Dloc&&(x[0]>Mbig&&y[1]<Mloc||y[0]>Mbig&&x[1]<Mloc)||
     kind==="low"&&axis===1&&d[1]<=Dloc&&x[0]>=Mbig){
    skip[1]++;continue;
  }
  const [R,L]=fastRefs(t);
  if(plateauCompare(t,q,d,x,y,L)||plateauCompare(t,sub(one,q),d,y,x,L)){skip[1]++;continue;}
  const xJ=minJ(x,d,L),yJ=minJ(y,d,L);
  if(xJ===null||yJ===null){skip[0]++;continue;}
  const mm=allmon(t,q);
  const Hlo=sum(mm.count.map(concaveE))[0];
  const rMix=div(sub(q,t),sub(one,mul(two,t)));
  const Jnormalized=xJ+mul(rMix,[yJ-xJ,yJ-xJ])[0];
  const dQ=sq(sub(half,q)), dBal=sq(mul(half,t));
  const gap=add(mul(rat(11,4),sub(dQ,dBal)),mul(rat(35,6),sub(sq(dQ),sq(dBal))));
  const B=mx([0n,div([Hlo,Hlo],mm.S)[0]-R,gap[0]]);
  if(B+Jnormalized>0n||div([countBound(t,q),countBound(t,q)],mm.S)[0]+Jnormalized>0n){skip[2]++;continue;}
  const dims=[t,q,d,val[1-axis]], ww=[12n,4n,3n,4n];
  const widths=dims.map((x,i)=>ww[i]*(x[1]-x[0]));
  const v=widths.indexOf(mx(widths)),x0=dims[v],p=(x0[0]+x0[1])/2n;
  if(p===x0[0]||p===x0[1])throw Error("precision exhausted");
  for(const c of [[x0[0],p],[p,x0[1]]]){const f=dims.slice();f[v]=c;todo.push([...f,r+1]);}
 }
 return {face,count,peak,skip,remain:0};
}

const jadd=(a,b)=>a.map((x,i)=>add(x,b[i]));
function jdiv1(a,b) {
 return [div(a[0],b[0]),div(sub(mul(a[1],b[0]),mul(a[0],b[1])),sq(b[0])),z];
}
function entropyJ(p){
 return [sum(p.map(x=>concaveE(x[0]))),neg(sum(p.map(x=>mul(x[1],ln(x[0]))))),z];
}
function monoJet(T,Q){
 let U=jsub(jet(one),Q),D=jprod(jsub(jet(one),T),jsub(jet(one),jmul(jet(two),T)));
 function pure(x){return jprod(x,jsub(x,T),jsub(x,jmul(jet(two),T)));};
 const P=[pure(U),jprod(jet(three),Q,U,jsub(U,T)),jprod(jet(three),Q,U,jsub(Q,T)),pure(Q)].map(x=>jdiv1(x,D));
 const S=jdiv1(jprod(jet(three),Q,U),jsub(jet(one),T));
 return [P,S,entropyJ(P),D];
}
function refJet(t,sig,res,doL=true) {
 const T=jet(t,one), qb=jsub(jet(half),jmul(jet(rat(sig,2)),T));
 const [,S0,H0]=monoJet(T,qb),R=jdiv1(H0,S0);
 if(!doL)return [R,null];
 const u=res===0?0:res===1?-1:1, Q=jadd(jet(oneThird),jmul(jet(rat(u,3)),T)),U=jsub(jet(one),Q);
 const A=jmul(jet(half),jsub(U,jmul(jet(rat(+(res!==0))),T))),B=jsub(U,A);
 const [P,S,_H,D]=monoJet(T,Q);
 const row=[P[0],
  jdiv1(jprod(jet(three),Q,A,jsub(A,T)),D),
  jdiv1(jprod(jet(rat(6)),Q,A,B),D),
  jdiv1(jprod(jet(three),A,Q,jsub(Q,T)),D),
  jdiv1(jprod(jet(three),Q,B,jsub(B,T)),D),
  jdiv1(jprod(jet(three),B,Q,jsub(Q,T)),D),
  P[3]];
 const L=jdiv1(jsub(entropyJ(row),jmul(R,S)),row[2]);
 return [R,L];
}
function verifyMonRefs(){
 let leaves=0,depth=0,margin=null;
 for(let sig=0;sig<2;sig++)for(let res=0;res<3;res++){
  const todo=[[[0n,maxT],0]];
  while(todo.length){
   const [t,d]=todo.pop();if(d>20)throw Error("reference derivative not covered");
   const [R,L]=refJet(t,sig,res);
   const bound=mx([R[1][1],L[1][1]]);
   if(bound<0n){
    leaves++;depth=Math.max(depth,d);margin=margin===null?-bound:mn([margin,-bound]);continue;
   }
   const m=(t[0]+t[1])/2n;todo.push([[t[0],m],d+1],[[m,t[1]],d+1]);
  }
 }
 return {leaves,depth,margin:margin.toString()};
}
const fastRefMemo=new Map();
function fastRefs(t){
 const k=t[0]; if(fastRefMemo.has(k))return fastRefMemo.get(k);
 const RR=[],LL=[];
 for(let a=0;a<2;a++)for(let b=0;b<3;b++){
  const [R,L]=testRefs([k,k],a,b);RR.push(R[1]);LL.push(L[1]);
 }
 const out=[mx(RR),mx(LL)];fastRefMemo.set(k,out);return out;
}

const bMemo=new Map();
const abs=(a)=>mx([a[1],-a[0]]);
function countBound(t,q) {
 const key=t.join("/")+"|"+q.join("/");
 if(bMemo.has(key))return bMemo.get(key);
 const tm=(t[0]+t[1])/2n,qm=(q[0]+q[1])/2n;
 const tp=[tm,tm],qp=[qm,qm];
 const U=allmon(tp,qp);
 const H0=sum(U.count.map(concaveE));
 const disT=mx([tm-t[0],t[1]-tm]),disQ=mx([qm-q[0],q[1]-qm]);
 const [,Sq,Hq]=monoJet(jet(t),jet(q,one));
 const [,St,Ht]=monoJet(jet(t,one),jet(q));
 let lo=null;
 for(let sig=0;sig<2;sig++){
  const R0=refJet(tp,sig,0,false)[0][0];
  const R=refJet(t,sig,0,false)[0];
  const partialQ=sub(Hq[1],mul(R[0],Sq[1]));
  const partialT=sub(sub(Ht[1],mul(R[1],St[0])),mul(R[0],St[1]));
  const base=sub(H0,mul(R0,U.S))[0];
  const lower=base-ce(abs(partialQ)*disQ,F)-ce(abs(partialT)*disT,F);
  lo=lo===null?lower:mn([lo,lower]);
 }
 if(bMemo.size<120000)bMemo.set(key,lo);
 return lo;
}

function plateauCompare(t,q,d,high,low,Lupper){
 if(high[0]<Mbig||low[0]<=0n)return false;
 const l=sub(one,q),qm=sub(q,t),lm=sub(l,t),cl=div(lm,l);
 const aj=div(mul(rat(3,2),qm),add(q,t));
 const delta=div(sub(mul(aj,sq(low)),div(sq(t),mul(two,sq(l)))),cl)[0];
 if(delta<=0n)return false;
 const highLO=[high[0],high[0]], lowHI=[low[1],low[1]],dHI=[d[1],d[1]];
 const pp=sub(sq(sub(one,lowHI)),sq(dHI));
 if(pp[0]<=0n)return false;
 const lowgain=add(sub(one,ln(mul(two,lowHI))),mul(half,ln(pp)))[0];
 const highrate=ln(div(sub(one,highLO),mul(two,highLO)))[1];
 const ratio=mul(div(qm,lm),low), LL=[2n*ln2[0],Lupper];
 let mnlo=F*F;
 for(const a of ratio)for(const b of LL) {
  const score=fl(delta*(b-highrate)+a*(lowgain-b),F);
  if(score<mnlo)mnlo=score;
 }
 return mnlo>0n;
}

function curveStrong(){
 const todo=[[[0n,maxT],[rat(1,10)[0],half[1]],0]];
 let ctr=0,dp=0,marg=null;
 while(todo.length){
  const [t,q,d]=todo.pop();if(++ctr>150000||d>21)throw Error("strong curvature not covered");
  const N=hyperT(t,q)[1],qi=sq(sub(half,q)),S=div(mul(three,mul(q,sub(one,q))),sub(one,t));
  const guard=sub(N,mul(mul(sq(S),S),add(rat(11,2),mul(rat(70),qi))));
  if(guard[0]>0n){dp=Math.max(dp,d);marg=marg===null?guard[0]:mn([marg,guard[0]]);continue;}
  if(d%3===1){const m=(t[0]+t[1])/2n;todo.push([[t[0],m],q,d+1],[[m,t[1]],q,d+1]);}
  else{const m=(q[0]+q[1])/2n;todo.push([t,[q[0],m],d+1],[t,[m,q[1]],d+1]);}
 }
 return {ctr,dp,marg:marg.toString()};
}

const uniform=certifySmall(),curvature=curveStrong(),references=verifyMonRefs();
if(JSON.stringify(uniform)!=='{"ctr":356,"maxDepth":6,"pass":181,"n2":349,"d2":11,"pass2":175,"local":"110523135090407"}' ||
 JSON.stringify(curvature)!=='{"ctr":29441,"dp":16,"marg":"1631915937"}' ||
 JSON.stringify(references)!=='{"leaves":22,"depth":2,"margin":"217376303039430"}')throw Error("auxiliary replay mismatch");
console.log(JSON.stringify({uniform,curvature,references}));
const expected=[273,3637,2125,1397,181,465,155,229,1275,2825,110223,172063];let total=0,i=0;
for(const k of ["zero","varmax","small","low","high","quad"])for(let axis=0;axis<2;axis++){
 const v=faceVerify(k,axis,300000);
 if(v.remain!==0||v.count!==expected[i++]||v.skip.reduce((a,b)=>a+b,0)*2!==v.count+1)
  throw Error("coverage or replay mismatch "+JSON.stringify(v));
 total+=v.count;
 console.log(JSON.stringify(v));
}
if(i!==12||total!==294848)throw Error("unexpected coverage");
console.log(JSON.stringify({verified:true,total}));
