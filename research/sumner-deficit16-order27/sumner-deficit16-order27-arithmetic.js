// Finite order-27, deficit-16 coverage arithmetic.
const U=[0,1,2,4,6,8,10,12,14,16,18,20,22,24,26,28],d=11,M=14;
function need(ok,label){if(!ok)throw Error(label);}
const failures=[];let tested=0;
for(let e=0;e<=M;e++){
 function part(m,min,B){
  if(!m){
   if(B.length>d)return;
   tested++;
   let p=0;
   for(const b of B.slice().sort((a,b)=>(U[b]-b)-(U[a]-a))){
    p+=b;if(p+U[b]-b>d+e){failures.push([e,...B]);return;}
   }
   return;
  }
  for(let w=min;w<=m;w++)part(m-w,w,[...B,w+1]);
 }
 part(e,1,[]);
}
need(tested===501&&JSON.stringify(failures)==="[[12,13],[13,14],[14,2,14],[14,15]]","Bad exceptional inward partitions");
const badRemote=[];
for(let i=1;i<=M;i++)for(let b=1;b+i<=M;b++)if(U[b]-b+Math.ceil(i/2)>d)badRemote.push([b,i]);
need(JSON.stringify(badRemote)==="[[13,1]]","Bad exceptional ordinary outward slot");
const thresholds=[[15,10],[20,11],[22,12],[25,13],[26,14],[26,15],[28,16]];
const prior=[];
for(const b of [2,5,6,7,8,9,10,11,12,13,14,15]){
 const n=28-b;
 const suit=thresholds.find(([min,k])=>n>=min&&d>=n-k);
 if(!suit){need(b>=14,"Missing certified predecessor "+b);prior.push([b,n,"centered"]);continue;}
 if(b!==2)need(d+1+n-suit[1]+1>n,"Need extra high-center geometry");
 prior.push([b,n,suit[1]]);
}
function coefficients(types,m){
 const f=[1n];
 for(let k=1;k<=m;k++){
  let s=0n;
  for(let a=1;a<=k;a++)for(let b=1;b<=a;b++)if(a%b===0)s+=BigInt(b)*(types[b]||0n)*f[k-a];
  need(s%BigInt(k)===0n,"Nonintegral coefficient");f[k]=s/BigInt(k);
 }
 return f;
}
const R=[0n,1n];
for(let b=2;b<=15;b++)R[b]=coefficients(R.map(x=>2n*x),b-1)[b-1];
const H=(b)=>(BigInt(b)*2n**BigInt(b-1)+(b%2?2n**BigInt((b-1)/2):0n))/2n-([3,5,7].includes(b)?BigInt(b+1):0n);
const inCounts=coefficients([0n,0n,...R.slice(3).map((x,i)=>x-(i+3>=5?H(i+3):0n))],6);
const low=40415n*inCounts[2]+1435n*inCounts[3]+143n*inCounts[4]+15n*inCounts[5]+3n*inCounts[6];
const tail=15*6+3*(7*5+7);
need(tail===216,"Structural late roster");
const strict=4485531429-863-244-596;
console.log(JSON.stringify({tested,failures,badRemote,prior,inCounts,low,tail,strict,total:strict+1051052605},(_,x)=>typeof x==="bigint"?String(x):x));