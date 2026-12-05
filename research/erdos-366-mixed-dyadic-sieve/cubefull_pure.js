"use strict";

const { gcd, root, productTree, remainders, primesThrough } = require("./batch_control");

function sweep(X, batchSize, report = ()=>{}) {
  if(X<1n)throw Error("bad bound");
  const U=root(X,3n), M=U+1n;
  const C=Number(root(U*U+U+1n,7n))+1;
  const B=Number(root(M,4n));
  if(!Number.isSafeInteger(C)||!Number.isSafeInteger(B))throw Error("reference sieve range");
  if(batchSize===undefined)batchSize=C;
  if(!Number.isSafeInteger(batchSize)||batchSize<1)throw Error("bad batch size");
  const primes=primesThrough(C).filter(p=>p%3n===1n);
  const P=primes.length?productTree(primes).at(-1)[0]:1n;
  const nonsquarefree=new Uint8Array(B+1);
  for(let p=2;p*p<=B;p++)for(let n=p*p;n<=B;n+=p*p)nonsquarefree[n]=1;
  let queue=[], beforeTests=0, afterTests=0, beforeHits=0, afterHits=0;
  function flush() {
    if(!queue.length)return;
    const residues=remainders(P,queue.map(x=>x.q));
    for(let i=0;i<queue.length;i++) {
      const {q,c,before}=queue[i];
      const r=gcd(q,residues[i]);
      if(q%r**3n)continue;
      let h=q;
      for(let g;(g=gcd(h,r))!==1n;)h/=g;
      if(![3n,4n,5n].some(e=>root(h,e)**e===h))continue;
      const cube=c**3n;
      if(before)beforeHits++;else afterHits++;
      report(before?[cube-1n,cube]:[cube,cube+1n]);
    }
    queue=[];
  }
  function add(c,before,hasThree) {
    if(c<2n || c>U || (!before && c**3n+1n>X))return;
    const v=c*c+(before?c:-c)+1n;
    if((v%3n===0n)!==hasThree || (hasThree && v%9n===0n))throw Error("valuation mismatch");
    const q=hasThree?v/3n:v;
    if(before)beforeTests++;else afterTests++;
    queue.push({q,c,before});
    if(queue.length>=batchSize)flush();
  }
  for(let b=1n;b<=BigInt(B);++b) {
    if(b%3n===0n||nonsquarefree[Number(b)])continue;
    for(let d=1n;b**4n*d**5n<=M;++d) {
      if(d%3n===0n||nonsquarefree[Number(d)]||gcd(b,d)!==1n)continue;
      const K=b**4n*d**5n;
      for(let e=1n;K*e<=M;e=e===1n?9n:3n*e) {
        const J=K*e;
        const A=root(M/J,3n);
        for(let a=1n;a<=A;++a) {
          if(a%3n===0n)continue;
          const u=J*a**3n;
          add(u+1n,true,e!==1n);add(u-1n,false,e!==1n);
        }
      }
    }
  }
  flush();
  return {beforeTests,afterTests,beforeHits,afterHits};
}
function oracle(X) {
  const v=new Uint8Array(X+2).fill(255);
  for(const pBig of primesThrough(X+1)){
    const p=Number(pBig);
    for(let n=p;n<=X+1;n+=p) {
      let z=n,e=0;while(z%p===0){z/=p;e++;}
      v[n]=Math.min(v[n],e);
    }
  }
  const checks=[0,0], hits=[0,0];
  for(let c=2;c*c*c<=X;c++)for(let i=0;i<2;i++){
    const sign=i===0?-1:1,N=c*c*c+sign;
    if(N>X)continue;
    let u=c+sign,j=0;while(u%3===0){u/=3;j++;}
    if(j!==1&&v[u]>=3)checks[i]++;
    if(v[N]>=3)hits[i]++;
  }
  return {beforeTests:checks[0],afterTests:checks[1],beforeHits:hits[0],afterHits:hits[1]};
}
if(process.argv.length>2){
  const X=BigInt(process.argv[2]),size=process.argv[3]?Number(process.argv[3]):undefined;
  const out=sweep(X,size,p=>console.log(p.map(String).join(" ")));
  console.log("X",String(X),JSON.stringify(out));
}else{
  let count=0;
  for(const X of [1,7,8,9,26,27,28,63,64,65,123,1000,10001,12168,100000,1000000]) {
    const o=oracle(X);
    for(const b of [1,13,97,undefined]){
      const q=sweep(BigInt(X),b);
      if(JSON.stringify(q)!==JSON.stringify(o))throw Error(JSON.stringify({X,b,q,o}));
      count++;
    }
  }
  console.log(count,"independent exact literal checks passed");
}
