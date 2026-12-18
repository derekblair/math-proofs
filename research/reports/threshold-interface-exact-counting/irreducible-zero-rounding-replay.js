const O=(p,m)=>{if(!p)throw Error(m)},b=(x,j)=>(x>>>j)&1,p=101,md=x=>(x%p+p)%p;
function w(x){let z=0;for(;x;x&=x-1)z++;return z;}
function inv(a){for(let i=1;i<p;i++)if(a*i%p===1)return i;throw Error("zero");}
let seed=112111;function r(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;}
let cases=0,fullRank=0,labels=0,sweeps=0,coef=0;
for(let d=1;d<=6;d++)for(let k=1;k<=Math.min(3,d);k++){
 const M=Array.from({length:1<<d},(_,i)=>i).filter(x=>w(x)===k), mats=new Map(),n=M.length;
 function state(x,s1,s2,t,u){
   const C=s1?0:s2?1:2,A=[1-s1,s1+1-s2,s1+s2],H=M.map(z=>Number((x&z)===z));
   const G=M.map(z=>A.map((v,i)=>Number(10*(w(x&z)-k)+3*v+t+b(u,i)>=2)));
   for(let i=0;i<n;i++)for(let j=0;j<3;j++)O(G[i][j]===H[i]*Number(j!==C||(t&&b(u,j))),"single LTF");
   O(2*t+G.flat().reduce((s,v)=>s+v)-2*H.reduce((s,v)=>s+v)===t*(2+H.reduce((s,h)=>s+h*b(u,C),0)),"true-zero raw identity");
   return [H,G];
 }
 for(let x=0;x<1<<d;x++)for(let s=0;s<4;s++)for(let t=0;t<2;t++)for(let u=0;u<8;u++){
    let [H,G]=state(x,b(s,0),b(s,1),t,u),a=[1,t,...H,...G.flat()];labels++;
    for(let i=0;i<a.length;i++)if(a[i]){
      if(!mats.has(i)){let v=inv(a[i]);mats.set(i,a.map(t=>md(v*t)));break;}
      let B=mats.get(i),v=a[i];a=a.map((q,j)=>md(q-v*B[j]));
    }
 }
 O(mats.size===2+4*n,"exact functional independence");fullRank+=mats.size;
 for(let round=0;round<11;round++){
  let a=M.map(()=>Array.from({length:3},()=>r(2))),sums=[0,0,0];
  for(let c=0;c<3;c++){
   const D=a.map(z=>z.reduce((s,v,i)=>s+(i===c?0:v),0)-1);
   sums[c]=D.filter(x=>x!==0).length;
   const V=Array.from({length:1<<d},(_,x)=>D.reduce((s,v,i)=>s+v*Number((x&M[i])===M[i]),0));
   for(let i=0;i<n;i++){
     let z=V.reduce((s,v,x)=>s+v*(w(x&M[i])%2?-1:1),0);
     O(z*2**k===D[i]*(k%2?-1:1)*2**d,"top-degree Fourier coefficient");coef++;
   }
  }
  O(sums.reduce((s,v)=>s+v,0)>=n,"some bad class per data subset");sweeps++;
 }
 cases++;
}
console.log({cases,fullRank,labels,sweeps,coef});