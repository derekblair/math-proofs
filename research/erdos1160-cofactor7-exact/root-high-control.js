"use strict";
console.log(JSON.stringify((()=>{const MAX=67, out=Array.from({length:MAX+1},()=>0n);
const g=(n)=>{let x=1n;for(let i=0;i<n;i++)x*=((1n<<BigInt(n))-(1n<<BigInt(i)));return x};const G=Array.from({length:MAX+4},(_,i)=>g(i));
const gauss=(n,k)=>{let x=1n;for(let i=0;i<k;i++)x*=((1n<<BigInt(n))-(1n<<BigInt(i)));return x/G[k]};
const g8=(n)=>{let x=1n;for(let i=0;i<n;i++)x*=((1n<<BigInt(3*n))-(1n<<BigInt(3*i)));return x};
const act=Array.from({length:MAX+1},()=>0n);
function shift(n){if(!Number.isSafeInteger(n)||n<0)throw Error("bad exponent "+n);return 1n<<BigInt(n);}
for(let s=0;s<=MAX;s++)for(let t=0;s+3*t<=MAX;t++)for(let u=0;s+3*(t+u)<=MAX;u++){
 if(t+u===0)continue;
 const q=MAX-s-3*(t+u), B=n=>n*(n-1)/2, R=Math.floor(q/3), size=(R+1)**2;
 const dp=Array((q+1)*size).fill(0n), ix=(i,j,k)=>i*size+j*(R+1)+k;dp[0]=1n;
 for(let y=0;y<=R;y++)for(let z=0;z+y<=R;z++)for(let x=0;x+3*(y+z)<=q;x++){
  const count=dp[ix(x,y,z)], k=s+x+3*(t+u+y+z), r=t+u+y+z;
  if(!count)throw Error("DP topological order");
  const m=s*(s+1)/2+3*t*u+s*x+3*u*y+3*t*z;
  const w=s*t+t+u+B(t)+2*B(u)+t*u+t*x+(s+t+u)*y+(t+2*u+1)*z;
  const v=s*u+t+u+2*B(t)+B(u)+t*u+u*x+(2*t+u+1)*y+(s+t+u)*z;
  if(k+1<=MAX)dp[ix(x+1,y,z)]+=count*shift(m);
  if(k+3<=MAX){
   dp[ix(x,y+1,z)]+=count*shift(3*w);
   dp[ix(x,y,z+1)]+=count*shift(3*v);
  }
  if(25*r>=2*k){
   out[k]+=count;
   if(k+1<=MAX&&t===u&&y===z){
    let L=0n;for(let j=0;2*j<=s;j++)L+=gauss(s,j)*gauss(s-j,j)*G[j]*shift((s-j)*x);
    act[k+1]+=count*L*g8(t)*shift(s+x+t*(x+3*(y+z)));
   }
  }
 }
}
const logs=[];for(let a=5;a<=MAX;a++){let n=a+3,l=(n-[-3,-2,-1][n%3])/3,d=n-l,D=d*(d+1)/2;
let good=shift(l*D)-(shift(d)-1n)*(1n+(shift(l)-1n)*(shift(d-1)-1n))*shift(l*(D-d+1))-(shift(l)-1n)*shift((l-1)*D);
const supply=good/(G[d]*G[l]);const cost=out[a]+act[a]; logs.push([a,supply.toString(2).length-cost.toString(2).length,supply>shift(a+3)*cost,supply>8n*cost]);}
return {range:[logs[0],logs.at(-1)],bad:logs.filter(r=>!r[2]),least:logs.reduce((a,b)=>a[1]<=b[1]?a:b)};})()));
