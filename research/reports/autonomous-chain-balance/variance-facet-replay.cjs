"use strict";
// Exact tests: subset DP on labelled finite posets and literal weak order maps.
function rng(seed) { return n => { seed ^= seed<<13; seed ^= seed>>>17; seed ^= seed<<5; return (seed>>>0)%n; }; }
function assert(ok, msg) { if (!ok) throw new Error(msg); }
function count(p, skip=0) {
  const n=p.length, full=(1<<n)-1, dp=new BigInt64Array(1<<n);
  dp[skip]=1n;
  for(let m=skip;m<=full;m++) {
    if((m&skip)!==skip || dp[m]===0n) continue;
    let z=full^m;
    while(z){const bit=z&-z,j=31-Math.clz32(bit);
      if((p[j]&~m)===0) dp[m|bit]+=dp[m];
      z^=bit;
    }
  }
  return dp[full];
}
{
  const rnd=rng(0x79ab2de1); let cases=0,qual=0,strict=0,oldMiss=0,varCert=0,equality=0;
  for(let trial=0;trial<1600;trial++) {
    const n=2+rnd(10),p=new Array(n).fill(0),density=7+rnd(62);
    for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<density)p[j]|=1<<i;
    const mins=p.map((x,i)=>x===0?i:-1).filter(x=>x>=0);
    for(const v of mins)for(const u of mins) {
      if(v===u)continue;
      const vb=1<<v,ub=1<<u,f=count(p,vb),g=count(p,ub),D=count(p,vb|ub);
      const C=count(p.map(x=>((x&vb)?(x|ub):x)),vb);
      const pa=p.slice();pa[u]|=vb;const A=count(pa);
      const pb=p.slice();pb[v]|=ub;const B=count(pb);
      const h=count(p.map((x,i)=>i===v?0:(x&~vb)|((x&ub)?vb:0)));
      cases++;
      assert(2n*A*f>=C*h,"clone lower bound");
      if(2n*A*f===C*h)equality++;
      if(BigInt(n-1)*D*h>BigInt(n)*f*g){
        varCert++;assert(2n*A>B,"clone criterion");
        if(g>f)oldMiss++;
      }
      if(40n*g<=41n*f){
        qual++;assert(2n*A>B,"41/40 near tie");
        if(200n*g>203n*f)strict++;
      }
    }
  }
  console.log({cases,qual,strict,varCert,oldMiss,equality});
}
{
  const rnd=rng(0x5336b9ad);let cases=0,checks=0,maps=0,strict=0;
  for(let trial=0;trial<500;trial++){
    const n=2+rnd(7),Q=1+rnd(6),p=new Array(n).fill(0),density=10+rnd(55);
    for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<density)p[j]|=1<<i;
    const mins=p.map((x,i)=>x===0?i:-1).filter(x=>x>=0);
    if(mins.length<2)continue;
    const v=mins[rnd(mins.length)],u=mins.filter(x=>x!==v)[rnd(mins.length-1)];
    const F=Array.from({length:Q+1},()=>new Array(Q+1).fill(0n)),vals=[],vb=1<<v,ub=1<<u;let h=0n;
    function rec(j){
      if(j===n){
        let a=Q,b=Q;
        for(let k=0;k<n;k++){if(p[k]&vb)a=Math.min(a,vals[k]);if(p[k]&ub)b=Math.min(b,vals[k]);}
        h+=BigInt((b+1)**2);
        for(let s=0;s<=a;s++)for(let t=0;t<=b;t++)F[s][t]++;
        maps++;return;
      }
      if(j===v||j===u){vals[j]=0;rec(j+1);return;}
      let min=0;for(let i=0;i<j;i++)if(p[j]&(1<<i))min=Math.max(min,vals[i]);
      for(let k=min;k<=Q;k++){vals[j]=k;rec(j+1);}
    }
    rec(0);
    const hb=F[0],hc=F.map((r,i)=>r[i]),res=hb.map((_,i)=>hb.slice(i).reduce((a,b)=>a+b,0n));
    const f=hb.reduce((a,b)=>a+b,0n),C=hc.reduce((a,b)=>a+b,0n);let A=0n;
    for(let s=0;s<=Q;s++){
      for(let t=s;t<=Q;t++){A+=F[s][t];assert(hb[s]*F[s][t]>=hc[s]*hb[t],"conditional association");checks++;}
      if(s>0){
        assert(hc[s]*hb[s-1]<=hc[s-1]*hb[s],"ratio monotonicity");
        assert(res[s]*hb[s-1]<=res[s-1]*hb[s],"residual monotonicity");
        checks+=2;
      }
    }
    assert(2n*f*A>=C*(h+f),"finite-grid clone inequality");
    if(2n*f*A>C*(h+f))strict++;
    cases++;
  }
  console.log({cases,checks,maps,strict});
}
