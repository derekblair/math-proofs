import assert from 'node:assert/strict';
function band(n, omitted) {
 const m=Array(n).fill(0n),d=Array(n).fill(0);
 for(let j=0;j<n;j++)for(let i=0;i<j;i++){
  if(omitted(i,j)){d[i]++;d[j]++;}
  else m[j]|=1n<<BigInt(i);
 }
 for(let z=0;z<n;z++)for(let x=0;x<z;x++) if(m[z]>>BigInt(x)&1n)
  assert.equal(m[x]&~m[z],0n);
 return [m,Math.max(...d)];
}
function count(p,a,b,D,i=-1,j=-1){
 const all=((1n<<BigInt(b))-1n)^((1n<<BigInt(a))-1n),cache=new Map(),ibit=i<0?0n:(1n<<BigInt(i));
 function f(m,k){
  if(k===b)return 1n;
  if(cache.has(m))return cache.get(m);
  let t=0n;
  for(let v=Math.max(a,k-D);v<Math.min(b,k+D+1);v++){
   const bit=1n<<BigInt(v);
   if(!(bit&m)&&!(p[v]&all&~m)&&(v!==j||m&ibit))t+=f(m|bit,k+1);
  }
  cache.set(m,t);return t;
 }
 return f(0n,a);
}
function bnom(n,k){let a=1n;for(let s=1;s<=k;s++)a=a*BigInt(n-s+1)/BigInt(s);return a;}
let checks=0,neq=0,interior=0,maximumRatio=0;
for(const n of [61,125,247])for(const mode of [0,1,2]){
 const [p,D]=band(n,(i,j)=>mode===0?(j-i===1):
  mode===1?(j-i<=2&&!(j-i===2&&i%17===0)):
  (j-i===1&&i%19!==4&&i%23!==8));
 const C=bnom(2*D,D),T=count(p,0,n,D);
 for(let i=0;i<n-1;i+=3)for(let j=i+1;j<Math.min(n,i+2*D);j++)if(!(p[j]>>BigInt(i)&1n)){
  const X=count(p,0,n,D,i,j);
  for(const t of [1,2,4,8,16,32]){
   const r=(t+2)*D,a=Math.max(0,i-r),b=Math.min(n,j+1+r);
   const Y=count(p,a,b,D,i,j),S=count(p,a,b,D),v=Y*T-X*S,abs=v<0n?-v:v;
   const num=2n*(C-1n)**BigInt(t),den=C**BigInt(t);
   assert(abs*den<=num*S*T);
   if(v)neq++;if(a&&b<n)interior++;checks++;
   maximumRatio=Math.max(maximumRatio,Number(abs*den)/Number(num*S*T));
  }
 }
}
console.log(JSON.stringify({checks,neq,interior,maximumRatio}));