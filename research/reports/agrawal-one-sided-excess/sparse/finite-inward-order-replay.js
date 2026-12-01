#!/usr/bin/env node
"use strict";

// No dependency beyond Node.js. Usage: node finite-inward-order-replay.js 33 64
// Optional --tree writes the partition as JSON after all exact checks.
// Floating point ranks split candidates, never accepts a rectangle.
function buildBase(nl,nh){

const S=1n<<48n,C=1n<<18n,H=1n<<35n,G=1n<<25n,E=281200233021440n;
const ce=(a,b)=>(a+b-1n)/b, min=(a,b)=>a<b?a:b, max=(a,b)=>a>b?a:b;
function rt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
function low(P,Q){let A=P-Q,D=P+Q,x=A,y=D,z=0n;for(let j=0n;j<16n;j++){z+=2n*S*x/((2n*j+1n)*y);x*=A*A;y*=D*D;}return z;}
const l2=low(2n,1n),lc=new Map(),sh=new Map(),mc=new Map(),ek=new Map(),kg=new Map();
function log(P,Q){if(Q===0n)return[0n,0n];const key=P+":"+Q;if(lc.has(key))return lc.get(key);let e=0n;while(P>2n*Q){Q*=2n;e++;}let z=low(P,Q)+e*l2,r=[z,z+17n*(e+1n)];lc.set(key,r);return r;}
function shape(P,R,K,Q){const key=[P,R,K,Q].join();if(sh.has(key))return sh.get(key);let lo,hi,den;
 if(!P){const l=log(Q,K),v=(Q-K)*S;lo=v-K*l[1];hi=v-K*l[0];den=Q;}
 else{const M=R*Q,k=P*K,l=M-k, A=log(R,P),B=log(R,R-P),D=log(M,k),F=log(M,l);lo=k*(A[0]-D[1])+l*(B[0]-F[1]);hi=k*(A[1]-D[0])+l*(B[1]-F[0]);den=P*Q;}
 const z=[max(0n,lo)/den/(1n<<30n),ce(ce(max(0n,hi),den),1n<<30n)];sh.set(key,z);return z;}
function exp(j){if(j===0n)return S;if(ek.has(j))return ek.get(j);let x=exp(j/2n),y=ce(x*x,S),v=j%2n?ce(y*E,S):y;ek.set(j,v);return v;}
function Kgrid(j){if(kg.has(j))return kg.get(j);const x=ce(j*exp(j)*C,1024n*S);kg.set(j,x);return x;}
function mass(m,k){if(k===0n)return C;const key=m*64n+k;if(mc.has(key))return mc.get(key);let q=1n,l=m-k;for(let i=0n;i<k;i++)q=q*(m-i)/(i+1n);const w=ce(C*q*k**k*l**l,m**m);mc.set(key,w);return w;}

const agrid=[0];for(let e=-14;e<0;e++)for(let j=0;j<32;j++)agrid.push((32+j)*2**(e+12));agrid.push(131072);
const qgrid=[];for(let e=-50;e<9;e++)for(let j=0;j<16;j++)qgrid.push(e<0?[BigInt(16+j),16n*(1n<<BigInt(-e))]:[BigInt(16+j)*(1n<<BigInt(e)),16n]);qgrid.push([512n,1n]);
const ra=new Map(), weights=new Map();function sw(n,k){const tag=n*1024+k;if(!weights.has(tag)){const N=BigInt(n),K=BigInt(k);weights.set(tag,rt(C*C*50n*N/(314n*K*(N-K)))+1n);}return weights.get(tag);}
function rate(n,k,ix){const [P,Q]=qgrid[ix],N=BigInt(n),K=BigInt(k),L=N-K;const tag=(n*1024+ix)*1024+k;if(ra.has(tag))return ra.get(tag);
 const a=log(K*Q,P), b=L>0n?log(N*Q-P,L*Q):[0n,0n];
 const v=[max(0n,K*a[0]-L*b[1]),max(0n,K*a[1]-L*b[0])];
 if(ra.size>350000){ra.clear();lc.clear();}
 ra.set(tag,v);return v;}
function fuse(lo,hi,a,b){const low=BigInt(a)*(lo/(1n<<30n)),up=BigInt(b)*ce(hi,1n<<30n);
 return low>=H?Kgrid(min(32768n,low/G)):up<=H?Kgrid(ce(up,G)):ce(1000n*C,2718n);}
const capcache=new Map();
function cmp(input){const tag=input.join();if(capcache.has(tag))return capcache.get(tag);
 const [nl,nh,i,j,u,v]=input,[P,Q]=qgrid[i],[R,S]=qgrid[j],a=agrid[u],b=agrid[v];if(2n*P>BigInt(nh)*Q)return [0n,0];
 const hL=2n*R<=BigInt(nl)*S?rate(nl,nl,j)[0]:BigInt(nl)*log(2n,1n)[0];
 let z=C*fuse(hL,rate(nh,nh,i)[1],a,b);
 for(let k=Math.floor(Number(P)/Number(Q))+1;k<nh;k++){
 const K=BigInt(k),lower=K*S>=R?rate(nh,k,j)[0]:0n,upper=rate(Math.max(nl,k+1),k,i)[1];
 z+=sw(Math.max(nl,k+1),k)*fuse(lower,upper,a,b);}
 const out=2n*(rt(C*C*BigInt(b)/131072n)+1n)*z;
 const r=[out,Number(out)/Number(C**3n)];capcache.set(tag,r);return r;}
let fail=[],leaf=[],calls=0,big=0;
function solve(b){calls++;const [z,x]=cmp(b);if(10000n*z<=7355n*C**3n){leaf.push(b);big=Math.max(big,x);return [1];}
 let best;for(const d of [0,2,4])for(const u of [1,2,3]){const m=Math.floor((b[d]*(4-u)+b[d+1]*u)/4);if((d===0?m<b[d]:m<=b[d])||m>=b[d+1])continue;
 const l=b.slice(),r=b.slice();l[d+1]=m;r[d]=d===0?m+1:m;const x=cmp(l)[1],y=cmp(r)[1],score=4*Math.max(x,y)+x+y;if(!best||score<best.s)best={s:score,d,m,l,r};}
 if(!best){fail.push([b,x]);return [2];}return [best.d,best.m,solve(best.l),solve(best.r)];}
const last=qgrid.findIndex(([a,b])=>2n*a>=BigInt(nh)*b);
const hx=[nl,nh,0,last,0,agrid.length-1],tree=solve(hx);
return {leaf,fail,calls,big,tree,hx,last,agrid,qgrid};
}

function buildDense(nl,nh){

const S=1n<<48n,C=1n<<18n,H=1n<<35n,G=1n<<25n,E=281200233021440n;
const ce=(a,b)=>(a+b-1n)/b, min=(a,b)=>a<b?a:b, max=(a,b)=>a>b?a:b;
function rt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
function low(P,Q){let A=P-Q,D=P+Q,x=A,y=D,z=0n;for(let j=0n;j<16n;j++){z+=2n*S*x/((2n*j+1n)*y);x*=A*A;y*=D*D;}return z;}
const l2=low(2n,1n),lc=new Map(),sh=new Map(),mc=new Map(),ek=new Map(),kg=new Map();
function log(P,Q){if(Q===0n)return[0n,0n];const key=P+":"+Q;if(lc.has(key))return lc.get(key);let e=0n;while(P>2n*Q){Q*=2n;e++;}let z=low(P,Q)+e*l2,r=[z,z+17n*(e+1n)];lc.set(key,r);return r;}
function shape(P,R,K,Q){const key=[P,R,K,Q].join();if(sh.has(key))return sh.get(key);let lo,hi,den;
 if(!P){const l=log(Q,K),v=(Q-K)*S;lo=v-K*l[1];hi=v-K*l[0];den=Q;}
 else{const M=R*Q,k=P*K,l=M-k, A=log(R,P),B=log(R,R-P),D=log(M,k),F=log(M,l);lo=k*(A[0]-D[1])+l*(B[0]-F[1]);hi=k*(A[1]-D[0])+l*(B[1]-F[0]);den=P*Q;}
 const z=[max(0n,lo)/den/(1n<<30n),ce(ce(max(0n,hi),den),1n<<30n)];sh.set(key,z);return z;}
function exp(j){if(j===0n)return S;if(ek.has(j))return ek.get(j);let x=exp(j/2n),y=ce(x*x,S),v=j%2n?ce(y*E,S):y;ek.set(j,v);return v;}
function Kgrid(j){if(kg.has(j))return kg.get(j);const x=ce(j*exp(j)*C,1024n*S);kg.set(j,x);return x;}
function mass(m,k){if(k===0n)return C;const key=m*64n+k;if(mc.has(key))return mc.get(key);let q=1n,l=m-k;for(let i=0n;i<k;i++)q=q*(m-i)/(i+1n);const w=ce(C*q*k**k*l**l,m**m);mc.set(key,w);return w;}

const agrid=[0];for(let e=-14;e<0;e++)for(let j=0;j<32;j++)agrid.push((32+j)*2**(e+12));agrid.push(131072);
const qgrid=[];for(let e=-50;e<4;e++)for(let j=0;j<16;j++)qgrid.push(e<0?[BigInt(16+j),16n*(1n<<BigInt(-e))]:[BigInt(16+j)*(1n<<BigInt(e)),16n]);for(let j=32;j<=1024;j++)qgrid.push([BigInt(j),2n]);
const cutIdx=new Map(qgrid.map(([a,b],i)=>[a*2n%b===0n?Number(a*2n/b):0,i]));
const ra=new Map(), weights=new Map();function sw(n,k){const tag=n*1024+k;if(!weights.has(tag)){const N=BigInt(n),K=BigInt(k);weights.set(tag,rt(C*C*50n*N/(314n*K*(N-K)))+1n);}return weights.get(tag);}
function rate(n,k,ix){const [P,Q]=qgrid[ix],N=BigInt(n),K=BigInt(k),L=N-K;const tag=(n*4096+ix)*1024+k;if(ra.has(tag))return ra.get(tag);
 const a=log(K*Q,P), b=L>0n?log(N*Q-P,L*Q):[0n,0n];
 const v=[max(0n,K*a[0]-L*b[1]),max(0n,K*a[1]-L*b[0])];
 if(ra.size>350000){ra.clear();lc.clear();}
 ra.set(tag,v);return v;}
function fuse(lo,hi,a,b){const low=BigInt(a)*(lo/(1n<<30n)),up=BigInt(b)*ce(hi,1n<<30n);
 return low>=H?Kgrid(min(32768n,low/G)):up<=H?Kgrid(ce(up,G)):ce(1000n*C,2718n);}
const capcache=new Map();
function cmp(input){const tag=input.join();if(capcache.has(tag))return capcache.get(tag);
 const [nl,nh,i,jo,u,v]=input,j=Math.min(jo,cutIdx.get(nh)??jo),[P,Q]=qgrid[i],[R,S]=qgrid[j],a=agrid[u],b=agrid[v];if(2n*P>BigInt(nh)*Q)return [0n,0];
 const hL=2n*R<=BigInt(nl)*S?rate(nl,nl,j)[0]:BigInt(nl)*log(2n,1n)[0];
 let z=C*fuse(hL,rate(nh,nh,i)[1],a,b);
 for(let k=Math.floor(Number(P)/Number(Q))+1;k<nh;k++){
 const K=BigInt(k),lower=K*S>=R?rate(nh,k,j)[0]:0n,upper=rate(Math.max(nl,k+1),k,i)[1];
 z+=sw(Math.max(nl,k+1),k)*fuse(lower,upper,a,b);}
 const out=2n*(rt(C*C*BigInt(b)/131072n)+1n)*z;
 const r=[out,Number(out)/Number(C**3n)];capcache.set(tag,r);return r;}
let fail=[],leaf=[],calls=0,big=0;
function solve(b){calls++;const [z,x]=cmp(b);if(10000n*z<=7355n*C**3n){leaf.push(b);big=Math.max(big,x);return [1];}
 let best;for(const d of [0,2,4])for(const u of [1,2,3]){const m=Math.floor((b[d]*(4-u)+b[d+1]*u)/4);if((d===0?m<b[d]:m<=b[d])||m>=b[d+1])continue;
 const l=b.slice(),r=b.slice();l[d+1]=m;r[d]=d===0?m+1:m;const x=cmp(l)[1],y=cmp(r)[1],score=4*Math.max(x,y)+x+y;if(!best||score<best.s)best={s:score,d,m,l,r};}
 if(!best){fail.push([b,x]);return [2];}return [best.d,best.m,solve(best.l),solve(best.r)];}
const last=qgrid.findIndex(([a,b])=>2n*a>=BigInt(nh)*b);
const hx=[nl,nh,0,last,0,agrid.length-1],tree=solve(hx);
return {leaf,fail,calls,big,tree,hx,last,agrid,qgrid};
}

function verifier(){

const S=1n<<48n,C=1n<<18n,H=1n<<35n,G=1n<<25n,E=281200233021440n;
const ce=(a,b)=>(a+b-1n)/b, min=(a,b)=>a<b?a:b, max=(a,b)=>a>b?a:b;
function rt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
function low(P,Q){let A=P-Q,D=P+Q,x=A,y=D,z=0n;for(let j=0n;j<16n;j++){z+=2n*S*x/((2n*j+1n)*y);x*=A*A;y*=D*D;}return z;}
const l2=low(2n,1n),lc=new Map(),sh=new Map(),mc=new Map(),ek=new Map(),kg=new Map();
function log(P,Q){if(Q===0n)return[0n,0n];const key=P+":"+Q;if(lc.has(key))return lc.get(key);let e=0n;while(P>2n*Q){Q*=2n;e++;}let z=low(P,Q)+e*l2,r=[z,z+17n*(e+1n)];lc.set(key,r);return r;}
function shape(P,R,K,Q){const key=[P,R,K,Q].join();if(sh.has(key))return sh.get(key);let lo,hi,den;
 if(!P){const l=log(Q,K),v=(Q-K)*S;lo=v-K*l[1];hi=v-K*l[0];den=Q;}
 else{const M=R*Q,k=P*K,l=M-k, A=log(R,P),B=log(R,R-P),D=log(M,k),F=log(M,l);lo=k*(A[0]-D[1])+l*(B[0]-F[1]);hi=k*(A[1]-D[0])+l*(B[1]-F[0]);den=P*Q;}
 const z=[max(0n,lo)/den/(1n<<30n),ce(ce(max(0n,hi),den),1n<<30n)];sh.set(key,z);return z;}
function exp(j){if(j===0n)return S;if(ek.has(j))return ek.get(j);let x=exp(j/2n),y=ce(x*x,S),v=j%2n?ce(y*E,S):y;ek.set(j,v);return v;}
function Kgrid(j){if(kg.has(j))return kg.get(j);const x=ce(j*exp(j)*C,1024n*S);kg.set(j,x);return x;}
function mass(m,k){if(k===0n)return C;const key=m*64n+k;if(mc.has(key))return mc.get(key);let q=1n,l=m-k;for(let i=0n;i<k;i++)q=q*(m-i)/(i+1n);const w=ce(C*q*k**k*l**l,m**m);mc.set(key,w);return w;}

const FQ=1n<<54n;
function gcd(x,y){while(y){let z=x%y;x=y;y=z;}return x;}
function exactRate(n,k,p,q){const l=n-k,D=n*q,A=log(D,p),B=log(D,D-p),C=log(n,k),E=log(n,l);
 let lo=k*(A[0]-C[1])+l*(B[0]-E[1]),hi=k*(A[1]-C[0])+l*(B[1]-E[0]);
 return [max(0n,lo),max(0n,hi)];}
function kernel(lo,hi,a,b){const L=a*(lo/(1n<<30n)),U=b*ce(hi,1n<<30n);
return L>=H?Kgrid(min(32768n,L/G)):U<=H?Kgrid(ce(U,G)):ce(1000n*C,2718n);}
const cacheW=new Map(),cacheR=new Map();
function r(n,k,p,q){const key=[n,k,p,q].join();if(cacheR.has(key))return cacheR.get(key);
const u=gcd(p,q),v=exactRate(n,k,p/u,q/u);if(cacheR.size>300000){cacheR.clear();lc.clear();}cacheR.set(key,v);return v;}
function w(m,k){const tag=m*1024n+k;if(cacheW.has(tag))return cacheW.get(tag);const v=rt(C*C*50n*m/(314n*k*(m-k)))+1n;
cacheW.set(tag,v);return v;}
function evaluate([m,M,lo,hi,a,b]){m=BigInt(m);M=BigInt(M);a=BigInt(a);b=BigInt(b);lo=BigInt(lo);hi=min(BigInt(hi),M*FQ/2n);
if(lo>hi)return 0n;
const x=gcd(gcd(lo,hi),FQ),P=lo/x,Q=FQ/x,R=hi/x;
const al=2n*R<=m*Q?r(m,m,R,Q)[0]:m*log(2n,1n)[0];
let s=C*kernel(al,r(M,M,P,Q)[1],a,b);
for(let j=P/Q+1n;j<M;j++){
 const n=max(m,j+1n),low=R<=j*Q?r(M,j,R,Q)[0]:0n,up=r(n,j,P,Q)[1];
 s+=w(n,j)*kernel(low,up,a,b);
}
return 2n*(rt(C*C*b/131072n)+1n)*s;}

return function verify(tree){
  let count=0, highest=0n, terms=0;
  const toCommon = i => tree.qgrid[i][0]*FQ/tree.qgrid[i][1];
  for(const [m,M,i,j,k,l] of tree.leaf){
    const L=toCommon(i),U=toCommon(j);
    const z=evaluate([m,M,L,U,tree.agrid[k],tree.agrid[l]]);
    if(z*10000n>7357n*C**3n)throw Error("exact evaluator rejected "+[m,M,i,j,k,l].join(","));
    if(z>highest)highest=z;
    if(z>0n)terms+=M-Number(L/FQ);
    count++;
  }
  return {checked:count, maximumNumerator:highest.toString(), denominator:(C**3n).toString(), countTerms:terms};
}

}
const ranges=[[33,64],[65,128],[129,256],[257,384],[385,512],[513,768],[769,1023]];
function run(lo,hi,withTree){
 if(!ranges.some(([l,h])=>l===lo&&h===hi))throw Error("choose a documented range "+ranges.map(a=>a.join(":")).join(","));
 const t=(lo<257?buildBase:buildDense)(lo,hi);
 if(t.fail.length)throw Error("search did not close "+JSON.stringify(t.fail.slice(0,4)));
 const result={nLo:lo,nHi:hi,...verifier()(t),treeNodes:t.calls};
 if(withTree)result.tree=t.tree;
 return result;
}
if(typeof process!=="undefined"){
 const [lo,hi,...args]=process.argv.slice(2);
 console.log(JSON.stringify(run(Number(lo),Number(hi),args.includes("--tree"))));
}
