// Independent arithmetic for the deficit-16 partial result.
const U=[0,1,2,4,6,8,10,15,17,19,20,22,23,24,26];
function assert(ok,message){if(!ok)throw Error(message);}
for(let e=0;e<=14;e++){
 function partitions(rem,min,jobs){
  if(!rem){
   if(jobs.length>13)return;
   let p=0;
   for(const b of jobs.slice().sort((a,b)=>(U[b]-b)-(U[a]-a))){
    p+=b;assert(p+U[b]-b<=13+e,"Inward centered partition");
   }
   return;
  }
  for(let s=min;s<=Math.min(13,rem);s++)partitions(rem-s,s,[...jobs,s+1]);
 }
 partitions(e,1,[]);
}
for(let k=1;k<=14;k++)for(let b=1;b<=14-k;b++)assert(U[b]-b+Math.ceil(k/2)<=13,"Inward allowance for outward arm");
for(const n of [29,30,31])for(let b=2;b<=15;b++){
 const d=n-16,pre=n+1-b;
 const cutoff=[[15,10],[20,11],[22,12],[25,13],[26,14],[27,15]].find(([m,k])=>pre>=m&&pre-k<=d);
 assert(cutoff,"Missing predecessor");
 const sum=d+1+pre-cutoff[1]+1;
 assert(sum>pre||(n===29&&b===2&&sum===pre),"Unaccounted predecessor equality");
}
const M=14;
function coeff(type,m){
 const f=[1n];
 for(let t=1;t<=m;t++){
  let sum=0n;
  for(let j=1;j<=t;j++)for(let b=1;b<=j;b++)if(j%b===0)sum+=BigInt(b)*(type[b]||0n)*f[t-j];
  assert(sum%BigInt(t)===0n,"Euler transform divisibility");
  f[t]=sum/BigInt(t);
 }
 return f;
}
const R=[0n,1n];
for(let b=2;b<=M+1;b++)R[b]=coeff(R.map(x=>2n*x),b-1)[b-1];
const H=b=>(BigInt(b)*2n**BigInt(b-1)+(b%2?2n**BigInt((b-1)/2):0n))/2n-([3,5,7].includes(b)?BigInt(b+1):0n);
const O=coeff(R,M),I=coeff([0n,...R.slice(2)],M),N=coeff([0n,...R.slice(2).map((a,i)=>a-H(i+2))],M);
const strict=I.reduce((a,v,e)=>a+v*O[M-e],0n),structural=I.reduce((a,v,e)=>a+(v-N[e])*O[M-e],0n);
assert(strict===4485531429n&&structural===2322512160n,"Raw census");
const lowerResidual=[0n,0n,40415n*N[2],1435n*N[3],143n*N[4],15n*N[5],3n*N[6]].reduce((a,x)=>a+x);
assert(lowerResidual===200214n,"Lower residual");
function binomial(n,k){let x=1n;for(let j=1;j<=k;j++)x=x*(n-BigInt(j-1))/BigInt(j);return x;}
const A=Array.from({length:16},()=>new Map()),F=Array.from({length:16},()=>new Map());
A[1].set(1,1n);F[1].set(1,1n);
function add(bin,k,c){bin.set(k,(bin.get(k)||0n)+c);}
for(let b=2;b<=15;b++){
 let rows=Array.from({length:b},()=>new Map());
 rows[0].set("0,0",1n);
 for(let child=1;child<b;child++)for(const [leaves,count] of A[child]){
  const next=rows.map(x=>new Map(x));
  for(let t=0;t<b;t++)for(const [k,p] of rows[t]){
   const [l,q]=k.split(",").map(Number);
   for(let z=1;t+z*child<b;z++)add(next[t+z*child],(l+z*leaves)+","+Math.min(2,q+z),p*binomial(2n*count+BigInt(z)-1n,z));
  }
  rows=next;
 }
 for(const [k,c] of rows[b-1]){
  const [l,q]=k.split(",").map(Number);
  add(A[b],l,c);add(F[b],l+Number(q===1),c);
 }
 assert([...F[b].values()].reduce((a,x)=>a+x)===R[b],"Rooted leaf inventory");
}
const cap28=[...F[15]].filter(([l])=>l>=6&&l<=12).reduce((a,[,x])=>a+x,0n);
assert(cap28===545626220n,"Order-15 inward leaf window");
const zeroOut=2340535n,cap27=cap28+F[15].get(5)+F[15].get(13);
const all=strict+1051052640n,open=zeroOut+lowerResidual+cap28;
const result={strict,structural,all,zeroOut,lowerResidual,cap28,cap27,open,
 stable:all-open,order30:all-open-3n,order29:all-36n-zeroOut-lowerResidual-cap27};
console.log(JSON.stringify(result,(_,x)=>typeof x==="bigint"?String(x):x));
