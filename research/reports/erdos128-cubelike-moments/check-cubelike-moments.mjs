import assert from "node:assert/strict";
function cubic(L,a,step,[u,v,w,x]) {
    const b=a+step;
    return x-(L+a+b)*w+(L*(a+b)+a*b)*v-L*a*b*u;
}
const mod=(a,b)=>((a%b)+b)%b;
const floor=(a,b)=>(a-mod(a,b))/b,ceil=(a,b)=>-floor(-a,b);
function gridPass(n,m,step) {
    const lower=2n*(2n*n/25n+1n)-m;
    const L=lower+mod(m-lower,step), moments=[n-1n,-m,n*m-m*m,-(m**3n)];
    if (L>=0n) return false;
    for(let a=L;a<=m;a+=step)if(cubic(L,a,step,moments)<0)return false;
    return true;
}
let base=0;
for(let r=1;r<=7;r++){
  const n=1n<<BigInt(r);
  for(let m=1n;m<=n/2n;m++){
    assert(m*(n-2n*m)/(2n*(n-m))<=2n*n/25n);
    base++;
  }
}
const r8=[];
for(let m=1n;m<=65n;m++)if(gridPass(256n,m,2n))r8.push(Number(m));
assert.deepEqual(r8,[]);
const r9=[];
for(let m=1n;m<=129n;m++)if(gridPass(512n,m,2n))r9.push(m);
assert.deepEqual(r9.map(Number),[124,125,126,127,128,129]);
const zero=r9.filter(m=>gridPass(512n,m,4n)).map(Number);
assert.deepEqual(zero,[129]);
function splitProfiles(n,m){
 const raw=2n*(2n*n/25n+1n)-m, results=[];
 for(const f of [0n,1n])for(let c=f?0n:2n;c<=(f?0n:m);c+=2n){
  let lower=f*(3n*m-2n),upper=m*m;
  for(const sign of [1n,-1n]){
   const principal=sign===1n?1n:0n,target=m-(sign===1n?0n:2n),L=raw+mod(target-raw,4n);
   const Mom=[n/2n-principal,sign*n*f/2n-principal*m,n*(m+sign*c)/2n-principal*m*m,-principal*m**3n];
   for(let a=L;a<=m;a+=4n){
    const x=cubic(L,a,4n,Mom);
    if(sign===1n){const lo=ceil(-2n*x,n);if(lo>lower)lower=lo;}
    else{const hi=floor(2n*x,n);if(hi<upper)upper=hi;}
   }
  }
  lower+=mod(f*(3n*m-2n)-lower,6n);
  if(lower<=upper)results.push([f,c,lower,upper].map(Number));
 }
 return results;
}
const nonzero=[];
for(const m of r9){const a=splitProfiles(512n,m);if(a.length)nonzero.push([Number(m),a.length]);}
assert.deepEqual(nonzero,[[127,13],[129,4]]);
console.log({base,r8Surviving:r8,r9Unsplit:r9.map(Number),zeroXor:zero,nonzeroXor:nonzero});
