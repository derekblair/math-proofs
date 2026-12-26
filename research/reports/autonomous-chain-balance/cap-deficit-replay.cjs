// Exact finite-grid cap-deficit stop-loss and convex-moment checks.
let seed=6241;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32}
let fixtures=0,maps=0,checks=0,monotone=0,convex=0;
for(let trial=0;trial<650;trial++){
  let n=1+Math.floor(rnd()*6),q=1+Math.floor(rnd()*5);
  let preds=Array.from({length:n},()=>[]);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rnd()<.27)preds[j].push(i);
  let A=[],B=[];for(let j=0;j<n;j++){if(rnd()<.4)A.push(j);if(rnd()<.4)B.push(j)}
  let ab=[],word=[];
  function rec(i){
    if(i===n){ab.push([Math.min(q,...A.map(j=>word[j])),Math.min(q,...B.map(j=>word[j]))]);return}
    let lo=Math.max(0,...preds[i].map(j=>word[j]));
    for(let v=lo;v<=q;v++){word.push(v);rec(i+1);word.pop()}
  }
  rec(0);const sum=f=>ab.reduce((a,[x,y])=>a+BigInt(f(x,y)),0n);
  const F=sum((a,b)=>b+1),C=sum((a,b)=>Math.min(a,b)+1),Y=sum((a,b)=>Math.max(b-a,0));
  const W=(s,t)=>sum((a,b)=>Number(a>=s&&b>=t));
  for(let t=0;t<=q+2;t++){
    const D=sum((a,b)=>Math.max(0,b-t+1)),L=sum((a,b)=>Math.max(0,b-Math.min(a,b)-t));
    if(F*L>Y*D)throw Error("stop loss violated");
    let byGrid=0n;
    for(let s=0;s<=q;s++)byGrid+=W(s,s+t);
    if(byGrid+L!==D||F!==C+Y||F*byGrid<C*D)throw Error("grid identity violated");
    for(let s=0;s<q;s++){
      let h=W(0,s),h1=W(0,s+1);
      if(W(s,s)*h1<W(s+1,s+1)*h||W(0,s+t)*h1<W(0,s+t+1)*h)throw Error("monotonicity violated");
      if(h*W(s,s+t)<W(s,s)*W(0,s+t))throw Error("association violated");
      monotone+=3;
    }
    checks++;
  }
  // Sum stop-loss at integer shifts with finite convex function increments.
  for(let p=2;p<=5;p++){
    let yPow=sum((a,b)=>BigInt(Math.max(b-a,0))**BigInt(p));
    // Discrete bound is a shifted stop-loss on b+1, but deficit uses b-c.
    let bPow=sum((a,b)=>BigInt(b+1)**BigInt(p));
    if(F*yPow>Y*bPow)throw Error("convex inequality violated");
    convex++;
  }
  fixtures++;maps+=ab.length;
}
console.log({fixtures,maps,checks,monotone,convex,status:"PASS"});

// Independent extension-count subset DP for the all-clone inequalities.
seed=401;let cloneChecks=0;
for(let trial=0;trial<500;trial++){
  let d=1+Math.floor(rnd()*7),P=Array(d).fill(0);
  for(let i=0;i<d;i++)for(let j=i+1;j<d;j++)if(rnd()<.27)P[j]|=1<<i;
  let A=0,B=0;
  for(let i=0;i<d;i++){if(rnd()<.4)A|=1<<i;if(rnd()<.4)B|=1<<i}
  function ext(k,kind){
    let N=d+k,pre=[...P,...Array(k).fill(0)];
    if(kind==="v"){
      for(let i=0;i<d;i++){if(A>>i&1)pre[i]|=1<<d;if(B>>i&1)for(let j=1;j<k;j++)pre[i]|=1<<(d+j)}
      for(let j=1;j<k;j++)pre[d+j]|=1<<d;
    }else for(let i=0;i<d;i++)if((kind==="c"?A|B:B)>>i&1)for(let j=0;j<k;j++)pre[i]|=1<<(d+j);
    let dp=Array(1<<N).fill(0n);dp[0]=1n;
    for(let s=0;s<dp.length;s++)if(dp[s])for(let j=0;j<N;j++)if(!(s>>j&1)&&!(pre[j]&~s))dp[s|1<<j]+=dp[s];
    return dp.at(-1);
  }
  let D=ext(0,"b"),f=ext(1,"b"),C=ext(1,"c");
  for(let p=1;p<=4;p++){
    let AP=ext(p+1,"v"),hp=ext(p,"b"),hp1=ext(p+1,"b");
    if(BigInt(p+1)*f*AP<C*hp1||BigInt(d+1)*D*AP>BigInt(d+p+1)*C*hp)throw Error("clone bound");
    cloneChecks++;
  }
}
console.log({cloneChecks,status:"PASS"});
