"use strict";
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
const mod=(a,b)=>((a%b)+b)%b;
function step(v,X){let w=0n;for(const x of X)w|=v<<x;return w;}
function residueBound(X,M){
 let C=1n;
 const queue=[{r:0n,v:0n,length:0n}], seen=new Set([0n]);
 for(let q=0;q<queue.length;q++){
   const a=queue[q];
   for(const x of X){
     const r=(a.r+x)%M;
     if(seen.has(r))continue;
     seen.add(r);
     const v=a.v+x,length=a.length+1n,deficit=M*length-v;
     if(v>C)C=v;if(deficit>C)C=deficit;
     queue.push({r,v,length});
   }
 }
 if(BigInt(seen.size)!==M)throw Error("residues must be connected");
 return C;
}
function findShift(bits,t,A,B){
 const keep=(1n<<(t+1n))-1n, low=t*A, upper=t*(B+1n);
 let p=1n; while(p<low)p<<=1n;
 let blocked=0n;
 for(;p<=upper;p<<=1n){
   const offset=p-low-t;
   // Index y=t−j is prohibited iff tX contains p−low−t+y.
   blocked|=(offset>=0n?bits>>offset:bits<<(-offset))&keep;
   if(blocked===keep)return null;
 }
 const good=keep^blocked, y=BigInt((good&(-good)).toString(2).length-1);
 return t-y;
}
function fringe(X,C){
 const accepted=new Set([0n]);
 for(let n=1n;n<C;n++)if(X.some(x=>x>0n&&x<=n&&accepted.has(n-x)))accepted.add(n);
 return accepted;
}
function decide(input){
 const S=[...new Set(input.map(x=>{
   if(typeof x==="number"&&!Number.isSafeInteger(x))throw Error("not a safe numeric length");
   const b=BigInt(x);if(b<1n)throw Error("length must be strictly positive");return b;
 }))].sort((a,b)=>a<b?-1:a>b?1:0);
 if(S.length===0)return {t:3n,j:0n,method:"empty"};
 const A=S[0],B=S[S.length-1],D=A+1n,E=B+1n;
 const X=S.map(x=>x-A),M=B-A,d=X.reduce(gcd,0n);
 if(d!==1n){
   if(d===0n)return {t:3n,j:1n-(3n*A)%2n,method:"singleton"};
   let odd=d;while(odd%2n===0n)odd/=2n;
   if(odd>1n)return {t:odd,j:0n,method:"odd-divisor"};
   return {t:3n,j:1n-(3n*A)%2n,method:"parity"};
 }
 if(E<2n*D){
   let p=1n;
   while(p<3n*D||p*(2n*D-E)<=D*E)p<<=1n;
   const t=p/D+1n;
   if(!(p<t*D&&t*E<2n*p))throw Error("interval arithmetic");
   return {t,j:t,method:"strict-dyadic-gap"};
 }
 const C=residueBound(X,M), cutoff=(E===2n*D?10n:3n)*C;
 let bits=1n;
 for(let t=1n;t<cutoff;t++){
   bits=step(bits,X);
   if(t>=3n){
     const j=findShift(bits,t,A,B);
     if(j!==null)return {t,j,method:"finite"};
   }
 }
 if(E>2n*D)return null;
 const FX=fringe(X,C),FY=fringe(X.map(x=>M-x),C);
 const modPower=new Map();
 let r=1n%D,k=0n;
 while(!modPower.has(r)){modPower.set(r,k);r=(2n*r)%D;k++;}
 const cycleStart=modPower.get(r),period=k-cycleStart;
 for(let h=0n;h<3n*C;h++){
   for(let e=h-C+1n;2n*e<h+C;e++){
     if(FX.has(h-e)||FY.has(2n*e-h))continue;
     let k0=modPower.get(mod(-e,D));
     if(k0===undefined||k0<cycleStart)continue;
     while((2n**k0)+e<cutoff*D)k0+=period;
     const t=((2n**k0)+e)/D;
     return {t,j:t-h,method:"periodic-fringe",k:k0,h,e};
   }
 }
 return null;
}
if(typeof module!=="undefined")module.exports={decide};
if(typeof require!=="undefined"&&typeof module!=="undefined"&&require.main===module){
 const ans=decide(process.argv.slice(2));
 console.log(JSON.stringify(ans,(_,v)=>typeof v==="bigint"?v.toString():v));
}
