"use strict";
const units=[];
function mul([a,b],[c,d]){return[a*c+2n*b*d,a*d+b*c];}
function norm([a,b]){return a*a-2n*b*b;}
function abs(x){return x<0n?-x:x;}
function power(z,e){let u=[1n,0n];while(e-->0)u=mul(u,z);return u;}
function sign([a,b]){
  if(a===0n)return b<0n?-1:b>0n?1:0;
  if(b===0n||(a>0n)===(b>0n))return a>0n?1:-1;
  return a*a>2n*b*b?(a>0n?1:-1):(b>0n?1:-1);
}
for(let j=-6;j<=6;j++){
  const unit=power(j<0?[-1n,1n]:[1n,1n],Math.abs(j));
  units.push(unit,unit.map(x=>-x));
}
function balanced(z){
  const n=abs(norm(z));
  if(!n)return false;
  const [a,b]=mul(z,z);
  return sign([a+n,b-n])>=0&&sign([a-n,b-n])<0;
}
function root(n,e){
  let lo=0n,hi=1n<<BigInt(Math.ceil(n.toString(2).length/e));
  while(hi-lo>1n){const mid=(lo+hi)/2n;if(mid**BigInt(e)<=n)lo=mid;else hi=mid;}
  return lo;
}
function* elements(R){
  const L=2n*root(R,2)+2n;
  for(let a=-L;a<=L;a++)for(let b=-L;b<=L;b++){
    if(a<0n||(a===0n&&b<=0n))continue;
    const z=[a,b],n=abs(norm(z));
    if(n&&n<=R&&balanced(z))yield [z,n];
  }
}
function exact(X){
  const hits=new Set();
  const statistics={pairs:0,balancedFree:0};
  for(const e of [3,4,5]){
    const [i,j]=[3,4,5].filter(x=>x!==e);
    for(const [a,na] of elements(root(X,i+e))){
      const r1=root(X/na**BigInt(i),j+e),r2=root(X/na**BigInt(i+e),j);
      for(const [b,nb] of elements(r1<r2?r1:r2)){
        statistics.pairs++;
        const K=mul(power(a,i),power(b,j));
        const cap=root(X/abs(norm(K)),e);
        for(const [z,nz] of elements(cap)){
          if(nz<na||nz<nb)continue;
          statistics.balancedFree++;
          const product=mul(K,power(z,e));
          for(const unit of units){
            const [x,y]=mul(unit,product);
            if(x===1n&&y>0n&&!(y%2n)&&2n*y*y<=X)hits.add(String(y/2n));
          }
        }
      }
    }
  }
  return {hits:[...hits].sort(),...statistics};
}
function cubefull(n){
  for(let p=2;p*p<=n;p++)if(n%p===0){
    let e=0;while(n%p===0){n/=p;e++;}if(e<3)return false;
  }
  return n===1;
}
for(const X of [8,9,1000,12167,12168,12169,1000000,10000000]){
  const result=exact(BigInt(X));
  const expected=[];
  for(let t=1;8*t*t<=X;t++)if(cubefull(8*t*t-1))expected.push(String(t));
  if(JSON.stringify(expected.sort())!==JSON.stringify(result.hits))throw Error("reverse mismatch");
  console.log(JSON.stringify({X,...result}));
}

