const U=[0,1,2,4,6,8,10,12,14,16,18,20,22,24,26,28];
function assert(ok,message){if(!ok)throw Error(message);}
const queueFail={};
for(const d of [13,14,15,16]){
 const bad=[];
 for(let e=0;e<=15;e++){
  function partitions(rem,min,jobs){
   if(!rem){
    if(jobs.length>d)return;
    let p=0;
    for(const b of jobs.slice().sort((a,b)=>(U[b]-b)-(U[a]-a))){
     p+=b;
     if(p+U[b]-b>d+e){bad.push([e,...jobs]);return;}
    }
    return;
   }
   for(let s=min;s<=Math.min(14,rem);s++)partitions(rem-s,s,[...jobs,s+1]);
  }
  partitions(e,1,[]);
 }
 if(d>=14)assert(!bad.length,"K17 inward");
 queueFail[d]=bad;
}
for(let k=1;k<=15;k++)for(let b=1;b<=15-k;b++)assert(U[b]-b+Math.ceil(k/2)<=13,"Outward arm left allowance");
const predecessors={};
for(const n of [31,32,33])for(let b=2;b<=16;b++){
 const d=n-17,pre=n+1-b;
 const cut=[[15,10],[20,11],[22,12],[25,13],[26,14],[27,15],[28,16]].find(([m,k])=>pre>=m&&pre-k<=d);
 assert(cut,"Missing pinned predecessor");
 const sum=d+1+pre-cut[1]+1;
 assert(sum>pre||(n===31&&b===2&&sum===pre),"Predecessor tie requires geometry");
 (predecessors[n]??=[]).push([b,pre,cut[1]]);
}
const deletions={};
for(const n of [30,31,32,33]){
 const host=2*n-3,types=[];
 for(const N of [host-1,host])for(let m=Math.ceil((N-1)/2);m<=30;m++){
  const D=BigInt(m*N-N*(N-1)/2),low=Number(D/BigInt(m-14));
  const available=m-low;
  const k=[1,2,3,4,5].find(z=>U[16-z]<=available);
  assert(k&&k<=4,"Lone order16 deletion");
  assert(m>=16+(n-18),"No space for extra inward leaves");
  types.push({N,m,low,available,k});
 }
 deletions[n]=types;
}
const M=15;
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

function binomial(n,k){let x=1n;for(let j=1;j<=k;j++)x=x*(n-BigInt(j-1))/BigInt(j);return x;}
const A=Array.from({length:17},()=>new Map()),F=Array.from({length:17},()=>new Map());
A[1].set(1,1n);F[1].set(1,1n);
function add(bin,k,c){bin.set(k,(bin.get(k)||0n)+c);}
for(let b=2;b<=16;b++){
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

const leaf15=[...F[16]].filter(([l])=>l>=7&&l<=13).reduce((a,[,x])=>a+x,0n);
const leaf16=[...F[16]].filter(([l])=>l>=6&&l<=13).reduce((a,[,x])=>a+x,0n);
const lowerResidual=[0n,0n,283664n*N[2],14455n*N[3],1435n*N[4],143n*N[5],15n*N[6],3n*N[7]].reduce((a,b)=>a+b,0n);
const unrooted=new Map(F[16]);
for(let i=1;i<16;i++)for(const [l,x] of A[i])for(const [k,y] of A[16-i])add(unrooted,l+k,-x*y);
const fixed=new Map([...A[8]].map(([l,w])=>[2*l,w]));
const atlas=[...unrooted].sort((a,b)=>a[0]-b[0]).filter(([l])=>l>=7&&l<=13).map(([l,count])=>{
 const fix=fixed.get(l)||0n;assert((count+fix)%2n===0n,"Reversal parity");
 return {l,count,fix,classes:(count+fix)/2n};
});
const atlasTotal=atlas.reduce((a,v)=>a+v.classes,0n);
const all=strict+5536584069n,open=leaf15+lowerResidual+13909481n;
console.log(JSON.stringify({queueFail,predecessors,deletions,R,strict,structural,all,zeroOut:O[15],lowerResidual,leaf15,leaf16,atlas,atlasTotal,open,baseStable:all-open,base32:all-open-3n,base31:all-open-37n},(_,x)=>typeof x==="bigint"?String(x):x));