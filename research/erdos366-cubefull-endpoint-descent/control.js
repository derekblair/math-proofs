"use strict";
const CHAINS=[[[3],[19],[571,174763],[9137,41113,274081]],[[5],[41,101,8101,268501],[809,821,10169,20201,32321,97213,98981,149077,181549,369661,414101,432281,486061],[6473,16421,25889,81353,203381,258569,387853,404021],[129461,207113,328421]],[[17],[41617,295937,354689]],[[257]],[[65537]],[[641,6700417]]];
const assert=(v,s)=>{if(!v)throw Error(s);};
function modpow(x,n,m){let r=1n;x%=m;while(n){if(n&1n)r=r*x%m;n>>=1n;x=x*x%m;}return r;}
function prime(n){if(n<2n)return false;for(let p=2n;p*p<=n;p++)if(n%p===0n)return false;return true;}
function val(n,p){let e=0;while(n%p===0n){n/=p;e++;}return e;}
function gcd(a,b){return b?gcd(b,a%b):a;}
function factors(n){
 const out=[];
 for(let p=2n;p*p<=n;p++){
  if(n%p===0n){const e=val(n,p);out.push([p,e]);n/=p**BigInt(e);}
 }
 if(n>1n)out.push([n,1]);return out;
}
function stages(){
 let primeChecks=0;const rows=[];
 for(let s=0;s<CHAINS.length;s++){
  let m=1n;
  for(const row of CHAINS[s]){
   let newM=m;for(const q of row){const p=BigInt(q),e=(1n<<BigInt(s))*m;assert(prime(p)&&p>2n,"prime");
    assert(modpow(2n,e,p)===p-1n&&modpow(2n,e,p*p)!==p*p-1n,"valuation exactly one");
    newM*=p*p;primeChecks++;
   }
   m=newM;
  }
  rows.push(m.toString());
 }
 assert(rows[0]==="342960700044945755827399822770951499689331724241","odd divisor");return {primeChecks,rows};
}
function squares(){
 let cases=0,oddChecks=0,eligible=0;
 for(let w=3n;w<=12001n;w+=2n){
  const a=(w-1n)/2n,b=(w+1n)/2n,n=w*w-1n;
  assert(gcd(a,b)===1n&&n===4n*a*b,"halves");
  const even=a%2n?b:a;assert(val(even,2n)===val(n,2n)-2,"two valuation");
  eligible+=Number(val(n,2n)>=5);
  for(const [p,e] of factors(a).concat(factors(b)))if(p!==2n){assert(val(n,p)===e,"odd valuation");oddChecks++;}
  cases++;
 }return {cases,oddChecks,eligible};
}
function powerDescent(){
 let comparisons=0, lifts=0;
 for(const p of [2n,3n,5n,7n,11n])for(let a=2n;a<=32n;a++){
  const v=a**(p*p);
  for(const sign of [1n,-1n]){
   if(sign<0n&&p===2n)continue;
   const sh=v-sign, top=v**p-sign;
   assert(top%sh===0n,"sign factor");
   for(const q of [2n,3n,5n,7n,11n,13n,17n,19n])if(sh%q===0n&&q!==p){
    assert(val(top,q)===val(sh,q),"other prime unchanged");comparisons++;
   }
   if(sh%p===0n){assert(val(sh,p)>=3,"own prime lifted");lifts++;}
  }
 }return {comparisons,lifts};
}
const known=[1093n,3511n].map(p=>{assert(prime(p),"known prime");const a=modpow(2n,p-1n,p*p*p);assert(a% (p*p)===1n&&a!==1n,"known only order two");return [p.toString(),a.toString()];});
console.log(JSON.stringify({certificate:stages(),halves:squares(),power:powerDescent(),knownPrimeCubeResidues:known}));
