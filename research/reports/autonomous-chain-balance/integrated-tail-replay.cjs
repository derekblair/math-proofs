"use strict";
let seed=0x2ce83061;
function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function count(p,skip=0){
  let n=p.length,full=(1<<n)-1,dp=Array(1<<n).fill(0n);dp[skip]=1n;
  for(let m=skip;m<=full;m++){if((m&skip)!==skip||dp[m]===0n)continue;let z=full^m;
    while(z){let bit=z&-z,j=31-Math.clz32(bit);if((p[j]&~m)===0)dp[m|bit]+=dp[m];z^=bit}}
  return dp[full];
}
function poset(n,density){let p=Array(n).fill(0);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<density)p[j]|=1<<i;return p}
let checks=0,strict=0;
for(let trial=0;trial<400;trial++){
  let n=2+rnd(7),p=poset(n,10+rnd(60)),mins=p.map((x,i)=>x===0?i:-1).filter(x=>x>=0);
  for(let v of mins)for(let u of mins){if(v===u)continue;
    let vb=1<<v,ub=1<<u,f=count(p,vb),C=count(p.map(x=>((x&vb)?x|ub:x)),vb);
    for(let r=1;r<=4;r++){
      let cp=0;for(let j=n;j<n+r-1;j++)cp|=1<<j;
      let pa=p.map((x,i)=>i===u?x|vb:x|((x&ub)?cp:0));
      let ph=p.map((x,i)=>i===v?0:(x&~vb)|((x&ub)?vb|cp:0));
      for(let j=n;j<n+r-1;j++){pa.push(vb);ph.push(0)}
      let A=count(pa),h=count(ph);
      if(BigInt(r+1)*A*f<C*h)throw Error("higher clone fails");
      if(BigInt(r+1)*A*f>C*h)strict++;checks++;
    }
  }
}
console.log({checks,strict});
seed=0x11ac8bef;
let cases=0,maps=0,thresholds=0;
for(let trial=0;trial<280;trial++){
  let n=2+rnd(6),q=2+rnd(4),p=poset(n,10+rnd(75)),mins=p.map((a,i)=>a===0?i:-1).filter(i=>i>=0);
  for(let v of mins)for(let u of mins){if(u===v)continue;
    let f=0n,C=0n,bs=Array(q+1).fill(0n),ds=Array(q+1).fill(0n),z=Array(n).fill(0);
    function rec(j){
      if(j===n){let a=q,b=q;for(let k=0;k<n;k++){if(p[k]&(1<<v))a=Math.min(a,z[k]);if(p[k]&(1<<u))b=Math.min(b,z[k]);}
        let c=Math.min(a,b);f+=BigInt(b+1);C+=BigInt(c+1);
        for(let l=0;l<=q;l++){bs[l]+=BigInt(Math.max(b-l+1,0));ds[l]+=BigInt(Math.max(b-c-l,0))}
        maps++;return;
      }
      if(j===u||j===v){rec(j+1);return}
      let lo=0;for(let i=0;i<j;i++)if(p[j]&(1<<i))lo=Math.max(lo,z[i]);
      for(z[j]=lo;z[j]<=q;z[j]++)rec(j+1);
    }
    rec(0);
    for(let l=0;l<=q;l++){if(f*ds[l]>(f-C)*bs[l])throw Error("tail fail");thresholds++}
    cases++;
  }
}
console.log({cases,maps,thresholds});
