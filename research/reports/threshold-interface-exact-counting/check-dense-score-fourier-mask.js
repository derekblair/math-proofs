'use strict';
const pc=x=>{let y=0;while(x){x&=x-1;y++}return y};
const pn=x=>pc(x)%2;
const seq=n=>Array.from({length:n},(_,i)=>i);
const syndrome=(x,D)=>seq(D).reduce((y,j)=>y^((x>>j&1)?j+1:0),0);
let seed=8731,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
const fac=d=>seq(d).reduce((s,j)=>s*BigInt(j+1),1n);
let evals=0,thresholdIdentityChecks=0,coefficients=0,pins=0;
for(const [n,k] of [[1,1],[3,1],[4,2],[7,2],[8,3],[10,3],[12,3]]){
 const D=(1<<k)-1,d=1<<(k-1),U=(1<<n)-1,M=1<<D,q=1<<n;
 const alpha=seq(M).map(w=>1n-(syndrome(w,D)?0n:1n<<BigInt(k)));
 const powers=seq(2*n+1).map(i=>BigInt(i-n)**BigInt(d)),coef=powers.slice(1).map((a,i)=>a-powers[i]);
 const C=BigInt(M)*fac(d),values=[];
 for(let y=0;y<q;y++){
  let acc=0n;
  for(let z=0;z<M;z++){
   const v=n-2*pc((z^y)&U);
   acc+=alpha[z]*powers[v+n];
   if((z+31*y)%181===0){
    let x=powers[0];for(let t=1-n;t<=n;t++)if(v>=t)x+=coef[t+n-1];
    if(x!==powers[v+n])throw Error('literal threshold sum');
    thresholdIdentityChecks++;
   }
   evals++;
  }
  if(acc!==C*alpha[y&(M-1)])throw Error('group character target');
  values.push(acc/C);
 }
 if(values.filter(x=>x>=1n).length!==q-q/(1<<k))throw Error('gap');
 const F=values.slice();
 for(let p=1;p<q;p<<=1)for(let i=0;i<q;i+=2*p)for(let j=0;j<p;j++){
   const a=F[i+j],b=F[i+j+p];F[i+j]=a+b;F[i+j+p]=a-b;
 }
 const support=seq((1<<k)-1).map(i=>i+1).map(a=>seq(D).reduce((m,j)=>m|(pn(a&(j+1))<<j),0));
 for(let m=0;m<q;m++){
   if(F[m]!== (support.includes(m)?-BigInt(q):0n))throw Error('level spectrum');
   coefficients++;
 }
 for(let j=0;j<200;j++){
   const P=rand(q);if(pc(P)>=d)continue;
   const Z=rand(q)&P,R=rand(q)&~P;
   if(pc(R)>=d-pc(P))continue;
   let v=0n;for(let x=0;x<q;x++)if((x&P)===Z)v+=values[x]*(pn(x&R)?-1n:1n);
   if(v)throw Error('conditioned moment');pins++;
 }
}
console.log({evals,thresholdIdentityChecks,coefficients,pins});

let relevant=0, composite=0;
for(const [k,g] of [[1,4],[2,2],[2,4],[3,2]]){
 const D=(1<<k)-1,n=D*g,q0=1<<k,sz=1<<n,W=q0*g+g+1;
 const scores=[],acc=[],T=W+g-1-q0*(g-2);
 for(let i=0;i<sz;i++){
  const s=j=>syndrome((i>>(D*j))&((1<<D)-1),D);
  let score=W*(s(0)?1:1-q0);for(let j=1;j<g;j++)score+=s(j)?1:1-q0;
  const yes=score>=T;if(yes!==Boolean(s(0)&&seq(g-1).some(j=>s(j+1))))throw Error('all-essential construction');
  scores.push(score);acc.push(yes);composite++;
 }
 const want=(q0-1)*(q0**(g-1)-1)*(sz/(q0**g));
 if(acc.filter(Boolean).length!==want||scores.reduce((a,b)=>a+b,0))throw Error('count/mean');
 for(let j=0;j<n;j++){
  if(!acc.some((x,i)=>x!==acc[i^(1<<j)]))throw Error('not essential');relevant++;
 }
}
console.log({relevant,composite});