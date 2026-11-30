
"use strict";
// Number counts are exact integers below 2^53; log and residual proofs use BigInt.
const F=1n<<40n;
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
function moments(n,w){
 let z=0,j=0,A=0,B=0,C=0;
 for(let i=0;i<n;i++){if((w>>i)&1){j++;A+=z;B+=z*z;C+=j*z;}else z++;}
 return [C3(z),(B-A)/2,z*A-B,j*A-C,(B+(1-2*z)*A+j*z*(z-1))/2,2*C-(j+1)*A,z*C2(j)-C+A,C3(j)];
}
function literal(n,w){
 const r=Array(8).fill(0);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)r[((w>>i)&1)*4+((w>>j)&1)*2+((w>>k)&1)]++;
 return r;
}
function bins(n,w){return [...w].reduce((x,t,i)=>x+(Number(t)<<i),0);}
function witness(n){
 const j=n>>1;
 let x=Math.floor(n/3),y=Math.round(n/3),z=n-x-y;
 if(n===4){x=z=1;y=2}
 if(n===5){x=z=1;y=3}
 return [bins(n,"1".repeat(j)+"0".repeat(n-j)),bins(n,"0".repeat(x)+"1".repeat(y)+"0".repeat(z)),[x,y,z]];
}
function primeData(N){
 const P=[];
 for(let i=2;i<=N;i++)if(!P.some(p=>i%p===0))P.push(i);
 const T=[Array(P.length).fill(0)];
 for(let i=1;i<=N;i++){
  let j=i,v=Array(P.length).fill(0);
  for(let k=0;k<P.length&&j>1;k++)while(j%P[k]===0){j/=P[k];v[k]+=i;}
  if(j!==1)throw Error("not factored");
  T.push(v);
 }
 return [P,T,P.map(log2Bounds)];
}
function vector(r,N,T){
 const out=T[N].slice();
 for(const k of r)for(let i=0;i<out.length;i++)out[i]-=T[k][i];
 return out;
}
function sign(v,L){
 let lo=0n,hi=0n,tie=true;
 for(let i=0;i<v.length;i++){
  if(v[i]===0)continue;
  if(!Number.isSafeInteger(v[i]))throw Error("unsafe exponent");
  tie=false;
  const e=BigInt(v[i]);lo+=e*L[i][+(e<0)];hi+=e*L[i][+(e>0)];
 }
 if(tie)return 0;
 if(lo>0n)return 1;
 if(hi<0n)return -1;
 throw Error("uncertified nonzero sign "+v);
}
function mixed(r){return r.slice(1,7).reduce((a,b)=>a+b,0);}
function certify(n){
 const N=C3(n), [a,b,lengths]=witness(n),ra=literal(n,a),rb=literal(n,b);
 const SA=mixed(ra), SB=mixed(rb), MB=rb[2]+rb[5];
 const [P,T,L]=primeData(N), VA=vector(ra,N,T), VB=vector(rb,N,T);
 const W=VA.map((v,i)=>SA*VB[i]-SB*v);
 if(sign(VA.map((v,i)=>v-(i===0?SA:0)),L)<0)throw Error("R < 1");
 if(sign(W.map((v,i)=>v-(i===0?SA*MB:0)),L)<0)throw Error("L < 1");
 if(3*MB<SB)throw Error("side witness hypot");
 const X=N*(SA-SB)+MB*(N-SA);
 if(4*SA*MB-4*MB*(N-SA)-Math.max(0,X)<=0)throw Error("nonpositive constant prior");
 let rows=0,ties=0,activeMaxSwitch=0,literalRows=0;
 for(let w=0;w<(1<<n);w++){
  const r=literal(n,w);
  if(n<=10){if(String(r)!==String(moments(n,w)))throw Error("moment formula");literalRows++;}
  if(r.some(v=>!Number.isSafeInteger(v)||v<0)||r.reduce((a,b)=>a+b)!==N)throw Error("row count");
  const V=vector(r,N,T), S=mixed(r), M=r[2]+r[5];
  const residual=V.map((v,i)=>SA*MB*v-MB*S*VA[i]-M*W[i]);
  const ss=sign(residual,L);
  if(ss<0)throw Error("negative residual at "+n+" "+w);
  if(!ss){ties++;let sw=0;for(let i=1;i<n;i++)sw+=(w>>i ^ w>>(i-1))&1;activeMaxSwitch=Math.max(activeMaxSwitch,sw);}
  rows++;
 }
 return {n,N,lengths,monotone:ra,twoSwitch:rb,SA,SB,MB,rows,ties,activeMaxSwitch,literalRows};
}

const expectedB=[6,8,6,10,8,8,8,10,6,10,8,8,8,10];
const records=Array.from({length:14},(_,i)=>certify(i+4));
for(let i=0;i<14;i++)if(records[i].rows!==2**(i+4)||records[i].ties!==expectedB[i]||
 records[i].activeMaxSwitch!==2)throw Error("coverage mismatch");
if(records.reduce((a,b)=>a+b.rows,0)!==262128)throw Error("wrong full count");
console.log(JSON.stringify(records));
