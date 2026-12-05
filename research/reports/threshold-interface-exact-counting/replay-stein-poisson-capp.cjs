"use strict";
const check=(x)=>{if(!x)throw Error("failed")};
const pc=x=>{let c=0;while(x){x&=x-1;++c}return c};
const w=(A,x)=>pc(A&x)%2?-1n:1n;
let rectangles=0, kernel=0, poisson=0, ih=0, trap=0;
for (const M of [2n,4n,8n,16n,32n]) for(let d=1n;d<=16n;d++){
 let s=0n;for(let j=1n;j<=M;j++)s+=j**(d-1n);
 check(d*s>=M**d&&d*s-M**d<=d*M**(d-1n));poisson++;
}
for(let n=1;n<=5;n++) for(let M of [2n,4n,8n])for(let j=1n;j<=M;j++)
 for(let A=0;A<1<<n;A++)for(let x=0;x<1<<n;x++){
  let s=0n;for(let v=0;v<1<<n;v++)s+=(M-j)**BigInt(pc(v))*(M+j)**BigInt(n-pc(v))*w(A,x^v);
  check(s===w(A,x)*j**BigInt(pc(A))*M**BigInt(n-pc(A))*2n**BigInt(n));kernel++;
 }
for(const [r,d] of [[2,1],[2,2],[2,3],[4,1]]){
 const n=2*r*d,m=(1<<d)-1;
 const raw=x=>{
  let z=0n;
  for(let i=0;i<r;i++)for(let j=0;j<r;j++)
   z+=w(i,j)*w(m<<(i*d),x)*w(m<<((j+r)*d),x);
  return z;
 };
 const W=Array.from({length:1<<n},(_,x)=>raw(x));
 const V=BigInt(r*r);
 for(let x=0;x<W.length;x++){
  let lap=0n,sq=0n;
  for(let i=0;i<n;i++){const b=(W[x]-W[x^(1<<i)])/2n;lap+=b;sq+=b*b}
  check(lap===BigInt(2*d)*W[x]&&sq===BigInt(2*d)*V);ih++;
 }
}
for(let a=-8n;a<=8n;a++)for(let b=-8n;b<=8n;b++){
 // Clear denominator 8; the signed trapezoid error for psi(x)=x^3 is exactly -2[(a-b)/2]^3.
 check(4n*(a**3n-b**3n)-6n*(a-b)*(a*a+b*b)===-2n*(a-b)**3n);trap++;
}
let seed=93295;const rr=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>12)%k};
for(let n=1;n<=9;n++) for(let q=1;q<=4;q++)for(let t=0;t<24;t++){
 let g=Array.from({length:q},()=>[Array.from({length:n},()=>rr(7)-3),rr(9)-4]); let a=Math.floor(n/2);
 const score=(z,L,R)=>g.map(([v,c])=>{let s=0;for(let i=L;i<R;i++) if(z>>(i-L)&1)s+=v[i];return s});
 const Y=Array.from({length:1<<(n-a)},(_,y)=>score(y,a,n));
 const all=Array.from({length:1<<n},(_,x)=>score(x,0,n));
 const c=g.map(x=>x[1]);
 // An independent static orthogonal counting implementation uses exact non-strict comparisons, including ties.
 const kd=(v,dep)=>{
  if(v.length<4)return b=>v.reduce((u,y)=>u+Number(y.every((z,j)=>z>=b[j])),0);
  const l=Array.from({length:q},(_,j)=>Math.min(...v.map(y=>y[j]))),h=Array.from({length:q},(_,j)=>Math.max(...v.map(y=>y[j])));
  let j=dep%q;v.sort((x,y)=>x[j]-y[j]);const m=Math.floor(v.length/2);
  const L=kd(v.slice(0,m),dep+1),R=kd(v.slice(m),dep+1);
  return b=>b.some((z,j)=>z>h[j])?0:b.every((z,j)=>z<=l[j])?v.length:L(b)+R(b);
 };
 const query=kd(Y,0);let got=0;
 for(let x=0;x<1<<a;x++)got+=query(score(x,0,a).map((z,j)=>c[j]-z));
 check(got===all.filter(x=>x.every((z,j)=>z>=c[j])).length);rectangles++;
}
console.log(JSON.stringify({poissonModes:poisson,noiseKernelWalsh:kernel,hadamardCubePoints:ih,trapezoidCubic:trap,smallFixedConjunctions:rectangles}));
