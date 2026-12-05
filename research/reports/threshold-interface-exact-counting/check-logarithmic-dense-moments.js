'use strict';
const assert=require('node:assert/strict');
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(a,b=1n){const g=gcd(a,b);return b<0n?[-a/g,-b/g]:[a/g,b/g];}
const add=(u,v)=>Q(u[0]*v[1]+v[0]*u[1],u[1]*v[1]),sub=(u,v)=>add(u,[-v[0],v[1]]),
 mul=(u,v)=>Q(u[0]*v[0],u[1]*v[1]),div=(u,v)=>Q(u[0]*v[1],u[1]*v[0]);
const smp=(u,v)=>u[0]*v[1]-v[0]*u[1],lcm=(a,b)=>a/gcd(a,b)*b,
 arr=(n,f)=>Array.from({length:n},(_,i)=>f(i)),zero=Q(0n),one=Q(1n);
const stat={histograms:0,integerMoments:0,denominatorChecks:0,relativeGaps:0,codes:0,codeCharacters:0,telescopes:0,scorePoints:0,essentialWitnesses:0,conditionalMoments:0,maxPrimitiveBits:0};
function hist(r,a,L) {
 const j=arr(r,i=>BigInt(i+1)),X=j.map(i=>(L*i)**2n);
 const g=s=>X.reduce((p,x)=>mul(p,Q(x-s*s,x)),one),g1=g(1n),ga=g(a);
 let v=[[1n,ga],[a,mul(Q(-1n,a),g1)]];
 const ell=(x,i)=>X.reduce((p,u,k)=>i===k?p:mul(p,Q(x-u,X[i]-u)),one);
 for(let i=0;i<r;i++){
  const c=div(sub(mul(ga,ell(1n,i)),mul(g1,ell(a*a,i))),Q(L*j[i]));
  v.push([L*j[i],[-c[0],c[1]]]);
 }
 const B=j.concat(j.map(x=>x+BigInt(r))).reduce(lcm,1n),ell2=BigInt(L.toString(2).length-1);
 const known=(1n<<(4n*BigInt(r)*(ell2+1n)))*B**4n*a;
 let D=1n;
 for(const [z,c] of v){assert.equal(known%c[1],0n);D=lcm(D,c[1]);stat.denominatorChecks++;}
 const e=v.map(([z,c])=>[z,c[0]*(D/c[1])]);
 const mass=e.reduce((p,[z,c])=>p+abs(c),0n),signedAcceptance=e.reduce((p,[z,c])=>p+c,0n);
 assert(signedAcceptance*a >= mass*(a-3n));stat.relativeGaps++;
 for(let d=1;d<2*r+2;d+=2){
  const S=e.reduce((p,[z,c])=>p+c*z**BigInt(d),0n);
  assert.equal(S,0n);stat.integerMoments++;
 }
 const leading=e.reduce((p,[z,c])=>p+c*z**BigInt(2*r+3),0n);
 const expected=mul(Q(D*(-1n)**BigInt(r)*X.reduce((p,x)=>p*x,1n)*(1n-a*a)),mul(ga,g1));
 assert.equal(expected[1],1n);assert.equal(leading,expected[0]);assert(leading!==0n);
 stat.histograms++;stat.maxPrimitiveBits=Math.max(stat.maxPrimitiveBits,D.toString(2).length);
 return {e,mass};
}
for(const r of [1,2,3,4,7,12,20,32,50,64])for(const a of [8n,16n,31n]){let L=1n;while(L<16n*a)L*=2n;hist(r,a,L);}
const parity=x=>{let s=0;while(x){x&=x-1;s^=1;}return s;};
function columns(k) {
 const q=1<<k,h=16*k,a=q>>1,b=a-1,r0=h>>2,W=[1n],T=[[1n]];
 for(let i=1;i<=h;i++){
  W.push(W[i-1]*BigInt(q-1));
  const term=arr(i+1,j=>(T[i-1][j]??0n)*BigInt(b)+(T[i-1][j-1]??0n)*BigInt(a));
  T.push(term);
 }
 const tail=T.map(row=>{let s=0n;return row.map(x=>(s+=x));});
 const w=arr(q,()=>0),V=[];
 const fn=(i,j)=>j<0?0n:tail[i][Math.min(i,j)];
 assert(BigInt(q-1)*fn(h,r0-1)<W[h]);
 for(let i=0;i<h;i++){
  let best=null,at=0;
  for(let v=1;v<q;v++){
   let score=0n;
   for(let z=1;z<q;z++)score+=fn(h-1-i,r0-1-w[z]-parity(z&v));
   if(best===null||score<best){at=v;best=score;}
  }
  V.push(at);for(let z=1;z<q;z++)w[z]+=parity(z&at);
 }
 assert(w.slice(1).every(x=>x>=r0));assert(V.every(v=>v>0));stat.codeCharacters+=q-1;stat.codes++;
 return V;
}
for(let k=1;k<=6;k++)columns(k);
function checkCompiler() {
 const columns=[1,2,3,1,2],h=columns.length,n=7,t=[-3,2,4,-1],q=4,scale=BigInt(q)*(1n<<BigInt(h))*120n;
 const coeff=arr(q,u=>BigInt(t.reduce((s,x,i)=>s+x*(parity(i&u)?-1:1),0)));
 const pow=(v,d)=>BigInt(v)**BigInt(d),fac=[1n,1n,2n,6n,24n,120n],bits=1<<h;
 for(let x=0;x<1<<n;x++){
  const syndrome=columns.reduce((p,v,i)=>((x>>i)&1)?p^v:p,0);
  let total=coeff[0]*(scale/BigInt(q));
  for(let z=0;z<bits;z++){
   let L=0;for(let i=0;i<n;i++)L+=parity(((x^z)>>i)&1)?-1:1;
   for(let u=1;u<q;u++){
    let mask=0;for(let i=0;i<h;i++)if(parity(u&columns[i]))mask|=1<<i;
    const d=arr(h,i=>(mask>>i)&1).reduce((a,b)=>a+b,0);
    let c=pow(-n,d);
    for(let j=1-n;j<=n;j++)if(L>=j)c+=pow(j,d)-pow(j-1,d);
    assert.equal(c,pow(L,d));stat.telescopes++;
    total+=coeff[u]*(120n/fac[d])*c*(parity(mask&z)?-1n:1n);
   }
  }
  assert.equal(total,BigInt(t[syndrome])*scale);stat.scorePoints++;
 }
}
checkCompiler();
function paddingAndEssential(){
 const a=2n,L=4n,{e,mass}=hist(1,a,L);let q=1n,k=0;
 while(q<4n*a*mass){q*=2n;k++;}
 const copies=2n*((q-1n)/(2n*mass)),rem=q-copies*mass;
 const V=columns(Math.min(k,5));
 assert((q&(q-1n))===0n&&rem>=1n&&rem<=2n*mass);
 const high=[],low=[];
 for(const [x,w] of e){
  const n=Number(abs(w)*copies);
  if(w>=0n){high.push(...Array(n).fill(x));low.push(...Array(n).fill(-x));}
  else{high.push(...Array(n).fill(-x));low.push(...Array(n).fill(x));}
 }
 high.push(1n,...Array(Number(rem-1n)).fill(-1n));low.push(1n,...Array(Number(rem-1n)).fill(-1n));
 assert.equal(high.length,Number(q)); assert.equal(low.length,Number(q));
 for(const H of [high,low]){
  assert.equal(H.filter(x=>x>=1n).length%2,1);
  for(const v of V){assert(H.some((x,i)=>(x>=1n)!==(H[i^v]>=1n)));stat.essentialWitnesses++;}
 }
 for(let h=0;h<=2;h++)for(let t=0;t<=10;t++){
  const shift=BigInt(t),pow=x=>(3n*x+shift)**BigInt(h);
  assert.equal(high.reduce((s,x)=>s+pow(x),0n),low.reduce((s,x)=>s+pow(x),0n));stat.conditionalMoments++;
 }
}
paddingAndEssential();
const affine={orthogonalChecks:0,alignedDifferences:0};
{
 const V=[1,2,3,1,2,0,0],h=V.length,dim=1<<h;
 const C=[1,2,3].map(a=>V.reduce((s,v,i)=>s+(parity(a&v)<<i),0));
 const A=arr(dim,x=>[1n,1n,1n,-3n][V.reduce((s,v,i)=>s^((x>>i&1)?v:0),0)]);
 const weight=x=>{let w=0;while(x){x&=x-1;w++;}return w;};
 for(let row=1;row<dim;row++)for(let k=0;k<dim;k++)if(weight(k)<=2){
  const good=C.every(c=>c!==k&&c!==(k^row));
  for(let b=0;b<2;b++){
   let z=0n;for(let x=0;x<dim;x++)if(parity(x&row)===b)z+=(parity(x&k)?-1n:1n)*2n*A[x];
   if(good){assert.equal(z,0n);affine.orthogonalChecks++;}
   else if(z!==0n)affine.alignedDifferences++;
  }
 }
 assert(affine.alignedDifferences>0);
}
function choose(n,k){let q=1n;for(let j=1;j<=k;j++)q=q*BigInt(n-k+j)/BigInt(j);return q;}
let sharpDenominators=0;
for(const r of [1,2,3,4,7,12,20,32,50,64])for(const L of [1n,2n,16n,128n]){
 const X=arr(r,i=>(L*BigInt(i+1))**2n);
 const bound=(2n*L)**BigInt(2*r-2)*choose(2*r,r);
 for(const s of [0n,1n,2n,3n,7n,L*BigInt(r),L*BigInt(r)+1n,3n*L*BigInt(r)+2n])for(let j=0;j<r;j++){
  const x=s*s;const ell=X.reduce((q,z,k)=>k===j?q:mul(q,Q(x-z,X[j]-z)),one);
  assert.equal(bound%ell[1],0n);sharpDenominators++;
 }
}
console.log({...stat,...affine,sharpDenominators});
