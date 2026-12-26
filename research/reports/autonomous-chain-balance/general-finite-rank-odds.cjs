const gcd=(a,b)=>b?gcd(b,a%b):a;
const f=(a,b)=>{const g=gcd(a,b);return[a/g,b/g]};
const add=([a,b],[c,d])=>f(a*d+b*c,b*d), mul=([a,b],[c,d])=>f(a*c,b*d), div=([a,b],[c,d])=>f(a*d,b*c), ge=([a,b],[c,d])=>a*d>=b*c;
const z=n=>[BigInt(n),1n], one=z(1), zero=z(0);
const prod=xs=>xs.reduce(mul,one);
const bin=(n,k)=>{let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n+1-i)/BigInt(i);return r};
const rise=(x,s)=>prod(Array.from({length:s},(_,j)=>z(x+j)));
let checks=0;
for(let n=4;n<=32;n++)for(let d=0;d<=Math.min(5,n-3);d++)for(const sizes of [[1,1],[1,2],[2,2],[1,1,1],[1,2,3],[1,1,1,1]]){const U=sizes.reduce((a,b)=>a+b,0);for(let R=d+1;R<=n-U;R++){
  const ms=new Map(),hs=new Map(),mus=new Map(); let weight=0n;
  for(let X=d+1;X<=R;X++)weight+=bin(X-1,d);
  for(const s of new Set([...sizes,U])){
   let m=zero,h=zero,mu=zero;
   for(let X=d+1;X<=R;X++){const w=[bin(X-1,d),weight],r=rise(X,s),den=prod(Array.from({length:s},(_,j)=>z(n-X-j)));m=add(m,div(mul(w,r),den));h=add(h,mul(w,r));mu=add(mu,mul(mul(w,r),z(X)))}
   ms.set(s,m);hs.set(s,h);mus.set(s,div(mu,h));
   const expected=mul(f(BigInt(d+1),BigInt(d+s+1)),rise(R+1,s));
   if(!ge(h,expected)||!ge(expected,h))throw Error("hockey");
   const expectedMu=f(BigInt((d+s+1)*(R+s+1)-s*(d+s+2)),BigInt(d+s+2));
   if(!ge(mus.get(s),expectedMu)||!ge(expectedMu,mus.get(s)))throw Error("mu");
  }
  let lower=div(hs.get(U),prod(sizes.map(s=>hs.get(s))));
  for(const s of sizes){const diff=f(BigInt((U-s)*(R-d-1)),BigInt((d+s+2)*(d+U+2)));lower=mul(lower,add(one,div(diff,add(z(n),mus.get(s)))))}
  if(!ge(div(ms.get(U),prod(sizes.map(s=>ms.get(s)))),lower))throw Error("ratio");
  checks++;
}}
console.log({checks});
