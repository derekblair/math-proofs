"use strict";
const gcd=(x,y)=>y?gcd(y,x%y):x;
const pow2=x=>x>0 && (BigInt(x)&(BigInt(x)-1n))===0n;
const masks=Array.from({length:4096},(_,i)=>i).slice(1);
function bitsMore(bits,X){let ret=0n;for(const x of X)ret|=bits<<BigInt(x);return ret}
const alive=(b,x)=>x>=0&&((b>>BigInt(x))&1n)===1n;
function semigroup(X,C){const d=Array(C).fill(false);d[0]=true;for(let i=1;i<C;i++)d[i]=X.some(x=>x>0&&x<=i&&d[i-x]);return x=>x>=0&&x<C&&d[x]}
function actualHas(bits,L,U){for(let p=1;p<=U;p*=2)if(p>=L&&alive(bits,p-L))return true;return false}
function equalityNear(t,h,D,C,X,Y) {for (let e=h-C+1;2*e<h+C;e++)if(pow2(t*D-e)&&!X(h-e)&&!Y(2*e-h))return true;return false}
let all=0, sat=0, fringe=0, equal=0, wide=0, residue=0;
for(const k of masks){
  const S=Array.from({length:12},(_,i)=>i+1).filter(x=>k&(1<<(x-1)));
  const A=S[0],B=S[S.length-1],X=S.map(x=>x-A),M=B-A,C=Math.max(1,M*(M-1));
  const d=X.reduce(gcd,0);++all;
  if(d!==1){
    let t=3,j=0;
    if(d===0){ j=1-(t*A)%2; } else {
      let odd=d;while(odd%2===0)odd/=2;if(odd>1)t=odd;else j=1-(t*A)%2;
    }
    let bits=1n;for(let i=0;i<t;i++)bits=bitsMore(bits,X);
    if(actualHas(bits,t*A+j,t*B+j))throw Error("congruence "+S);++residue;
    continue;
  }
  const Y=X.map(x=>M-x),left=semigroup(X,C),right=semigroup(Y,C);
  const isEq=B+1===2*(A+1),isWide=B+1>2*(A+1);
  let bits=1n;
  for(let t=1;t<=Math.max(10,3*C+2,isEq?10*C+16:0);t++){
    bits=bitsMore(bits,X);
    if(t===C||t===C+1||t===3*C||t===10*C||t===10*C+16){
      for(let n=C;n<=t*M-C;n++){if(!alive(bits,n))throw Error("central "+[S,t,n]);++sat;}
      if(t>=C)for(let z=0;z<C;z++){if(alive(bits,z)!==left(z)||alive(bits,t*M-z)!==right(z))throw Error("fringe "+[S,t,z]);fringe+=2;}
    }
    if(isWide&&t>=3*C){for(let j=0;j<=t;j++){++wide;if(!actualHas(bits,t*A+j,t*B+j))throw Error("wide "+[S,t,j]);}}
    if(isEq&&t>=10*C)for(let h=0;h<=t;h++){
      ++equal;const predicted=h<3*C&&equalityNear(t,h,A+1,C,left,right);
      if(predicted===actualHas(bits,t*(A+1)-h,t*(B+1)-h))throw Error("equality "+[S,t,h,predicted]);}
  }
}
const outcome={distinct_nonempty_sets:all,congruence_constructions:residue,center_memberships:sat,fringe_memberships:fringe,strict_wide_pairs:wide,equality_pairs:equal};
console.log(JSON.stringify(outcome));
