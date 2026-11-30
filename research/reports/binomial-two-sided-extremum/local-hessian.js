// BigInt directed interval arithmetic; no float comparisons certify anything.
const S=10n**18n;
function floor(p,q){ if(q<=0n)throw Error('bad denominator'); return p<0n?(p-q+1n)/q:p/q; }
const ceil=(p,q)=>-floor(-p,q);
const P=x=>[x,x];
const I=(a,b)=>{if(a>b)throw Error('reversed');return [a,b]};
const min=xs=>xs.reduce((a,b)=>a<b?a:b), max=xs=>xs.reduce((a,b)=>a>b?a:b);
const rat=(p,q)=>I(floor(p*S,q),ceil(p*S,q));
const plus=([a,b],[c,d])=>I(a+c,b+d);
const neg=([a,b])=>I(-b,-a);
const minus=(a,b)=>plus(a,neg(b));
const mul=([a,b],[c,d])=>{const p=[a*c,a*d,b*c,b*d];return I(floor(min(p),S),ceil(max(p),S))};
const inv=([a,b])=>{if(a<=0n)throw Error('singular interval');return I(floor(S*S,b),ceil(S*S,a))};
const div=(a,b)=>mul(a,inv(b));
const int=k=>P(k*S);
const byInt=([a,b],n)=>I(floor(a,n),ceil(b,n));
const square=([a,b])=>I(a<=0n&&0n<=b?0n:floor(min([a*a,b*b]),S),ceil(max([a*a,b*b]),S));
function log12(a,b){
  const z=rat(a-b,a+b),z2=square(z);
  let v=z,R=P(0n);
  for(let i=0n;i<22n;i++){ R=plus(R,byInt(v,2n*i+1n));v=mul(v,z2); }
  // 2·3^-45/(45(1−1/9)) < 10^-18.
  return I(2n*R[0],2n*R[1]+1n);
}
const LOG2=log12(2n,1n);
function logRat(a,b){
  if(a<=0n||b<=0n)throw Error('log domain');
  if(a<b)return neg(logRat(b,a));
  let n=0n;while(a>2n*b){b*=2n;n++;}
  return plus(log12(a,b),[n*LOG2[0],n*LOG2[1]]);
}
function expNeg(a) {
  let halves=0;
  a=I(a[0]>=0n?a[0]:0n,a[1]);
  while(a[1]>3n*S){a=byInt(a,2n);halves++;}
  let v=P(S),o=P(S);
  for(let k=1n;k<=38n;k++){v=byInt(mul(v,a),k);o=plus(o,v);}
  // 3^39/39!/(1−3/40) < 10^-18.
  o=inv(I(o[0],o[1]+1n));
  while(halves--)o=square(o);
  return o;
}
// e^(-j/4096) table. Alternating Taylor through the cubic and quadratic
// terms bounds one step in opposite directions; products propagate the interval.
const STEP=4096n, step=rat(1n,STEP), eHi=plus(minus(P(S),step),byInt(square(step),2n));
const eLo=minus(eHi,byInt(mul(square(step),step),6n));
const E=[P(S)];
for(let j=1n;j<=4n*STEP;j++)E.push(mul(E[E.length-1],I(eLo[0],eHi[1])));
function expTable([l,h]){
  if(h>4n*S)return expNeg([l,h]);
  let lo=ceil(h*STEP,S),hi=floor(l*STEP,S);
  return I(E[Number(lo)][0],E[Number(hi)][1]);
}
const PI=I(3141592653589793238n,3141592653589793239n);
function sinSmall(x){
  let v=x,z=square(x),sum=x;
  for(let k=1n;k<=11n;k++){
    v=byInt(mul(v,z),(2n*k)*(2n*k+1n));
    sum=plus(sum,k%2n?neg(v):v);
  }
  // Last included term is negative; the following positive one bounds the exact remainder.
  return I(sum[0],sum[1]+byInt(mul(v,z),24n*25n)[1]);
}
function probAt(j,n){
  if(j===0n)return P(0n);
  if(j===n)return P(S);
  return square(sinSmall(mul(PI,rat(j,2n*n))));
}
const cache=new Map();
function entropy(q){
  if(!cache.has(q)){
    let r=P(0n);
    if(q>0n)r=plus(r,mul(P(q),logRat(q,S)));
    if(q<S)r=plus(r,mul(P(S-q),logRat(S-q,S)));
    cache.set(q,r);
  }
  return cache.get(q);
}
function decompose(p){
  return [logRat(p,S),logRat(S-p,S)];
}
function DK(q,plog){
  const r=minus(entropy(q),plus(mul(P(q),plog[0]),mul(P(S-q),plog[1])));
  return I(max([0n,r[0]]),r[1]);
}
function dRange(q,p,pl,ph){
  const A=DK(q[0],pl),B=DK(q[0],ph),C=DK(q[1],pl),D=DK(q[1],ph);
  const low=q[1]<p[0]?C[0]:q[0]>p[1]?B[0]:0n;
  return I(low,max([A[1],B[1],C[1],D[1]]));
}
function hessian(){
  const N=1024n,PN=25n,TN=30n;
  const q=[];
  for(let j=0n;j<=N;j++)q.push(probAt(j,N));
  const qs=q.slice(1).map((v,j)=>I(q[j][0],v[1]));
  let ppHi=null,ttHi=null;
  for(let j=0n;j<PN;j++){
    const p=I(rat(40n*PN+10n*j,100n*PN)[0],rat(40n*PN+10n*(j+1n),100n*PN)[1]);
    const pn=minus(P(S),p), lp=decompose(p[0]), hp=decompose(p[1]);
    const data=qs.map(Q=>{
      const qn=minus(P(S),Q);
      return [dRange(Q,p,lp,hp), square(div(minus(p,Q),mul(p,pn))),plus(div(Q,square(p)),div(qn,square(pn)))];
    });
    for(let i=0n;i<TN;i++){
      const t=I(rat(160n*TN+30n*i,100n*TN)[0],rat(160n*TN+30n*(i+1n),100n*TN)[1]);
      const a=square(t);
      let sum=0n;
      for(const [D,d,d2] of data)sum+=mul(expTable(mul(a,D)),minus(mul(a,d),d2))[1];
      if(ppHi===null||sum>ppHi)ppHi=sum;
    }
  }
  const half=S/2n,logs=decompose(half), data=qs.map(Q=>dRange(Q,P(half),logs,logs));
  for(let i=0n;i<TN;i++){
    const t=I(rat(160n*TN+30n*i,100n*TN)[0],rat(160n*TN+30n*(i+1n),100n*TN)[1]);
    const a=square(t);
    let sum=0n;
    for(const D of data)sum+=mul(expTable(mul(a,D)),minus(mul(mul(int(4n),a),square(D)),mul(int(6n),D)))[1];
    if(ttHi===null||sum>ttHi)ttHi=sum;
  }
  if(ppHi>=0n||ttHi>=0n)throw Error('inconclusive '+ppHi+' '+ttHi);
  console.log({thetaCells:Number(N),pCells:Number(PN),tCells:Number(TN),upperPP:Number(ppHi)/Number(N*S),upperTT:Number(ttHi)/Number(N*S)});
}
hessian();
function centerBracket(){
  const N=32768n;
  const factor=I(1253314137315500250n,1253314137315500253n);
  if(2n*factor[0]**2n>=PI[0]*S||2n*factor[1]**2n<=PI[1]*S)throw Error('prefactor');
  // Symmetry lets average on theta∈[0,pi/4], with normalized width 1/N.
  const logs=decompose(S/2n),d=[];
  for(let j=0n;j<=N;j++){
    const [ql,qh]=probAt(j,2n*N);
    d.push(I(DK(qh,logs)[0],DK(ql,logs)[1]));
  }
  const unscaled=new Map();
  for(const t of [rat(174n,100n),rat(1745n,1000n)]){
    const a=square(t);
    let Z=P(0n),D1=P(0n);
    for(let i=0;i<Number(N);i++){
      const dBox=I(d[i+1][0],d[i][1]), u=mul(a,dBox), E=expNeg(u);
      Z=plus(Z,E);
      D1=plus(D1,mul(E,minus(P(S),mul(int(2n),u))));
    }
    unscaled.set(t[0],[mul(mul(factor,t),byInt(Z,N)),mul(factor,byInt(D1,N))]);
  }
  const [B0,D0]=unscaled.get(rat(174n,100n)[0]);
  const [,Dz]=unscaled.get(rat(1745n,1000n)[0]);
  if(D0[0]<=0n||Dz[1]>=0n)throw Error('critical point not bracketed');
  // A concave differentiable function is below its tangent at the left endpoint.
  const up=plus(B0,mul(D0,rat(5n,1000n)))[1];
  if(B0[0]<=10857n*S/10000n||up>=10858n*S/10000n)throw Error('value bracket');
  const out=([a,b])=>[String(a),String(b)];
  console.log({N:String(N),Dleft:out(D0),Dright:out(Dz),Bleft:out(B0),BstarUpper:String(up),scale:String(S)});
}
centerBracket();
