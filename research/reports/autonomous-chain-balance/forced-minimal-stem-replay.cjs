'use strict';
const assert=require('node:assert/strict');
let examples=0, long=0, guaranteed=0, rankCases=0, certifiedPairs=0;
function check(D){
  const n=D.length, N=1<<n, full=N-1;
  if(D.filter(x=>x===0).length!==2)return;
  const f=Array(N).fill(0n),g=f.slice();f[0]=g[full]=1n;
  function next(S,fn){for(let i=0;i<n;i++)if(!(S>>i&1)&&!(D[i]&~S))fn(i,S|1<<i);}
  for(let s=0;s<full;s++) next(s,(_,t)=>f[t]+=f[s]);
  for(let s=full-1;s>=0;s--)next(s,(_,t)=>g[s]+=g[t]);
  const E=f[full]; 
  const two=D.flatMap((x,i)=>!x?[i]:[]);
  const b=g[1<<two[0]]<=g[1<<two[1]]?two[0]:two[1], A=g[1<<b];
  if(3n*A>=E)return;
  const rank=Array(n+1).fill(0n);
  for(let s=0;s<full;s++)if(!(s>>b&1)&&!(D[b]&~s)){
    let k=0;for(let q=s;q;q&=q-1)k++;
    rank[k+1]+=f[s]*g[s|1<<b];
  }
  assert.equal(rank[1],A);
  const stem=[];let S=0, frontier;
  for(;;){
    const min=[];next(S,i=>{if(i!==b)min.push(i);});
    if(min.length!==1){frontier=min;break;}
    stem.push(min[0]);S|=1<<min[0];
  }
  let H=E, crossing=false;
  for(let i=1;i<=n;i++){
    const nextH=H-rank[i];
    assert(rank[i]<=A);
    assert(nextH*E<=H*(E-A));
    rankCases++;
    if(i<=stem.length){
      let count=0n;
      for(let s=0;s<full;s++)if(!(s>>b&1)&&!(D[b]&~s)&&(s>>stem[i-1]&1))count+=f[s]*g[s|1<<b];
      assert.equal(count,nextH);
      if(3n*nextH<=2n*E&&3n*H>2n*E){
        assert(3n*nextH>E); crossing=true;certifiedPairs++;
      }
    }
    H=nextH;
  }
  if(!crossing)assert(frontier.length>=2);
  if(stem.length>=2){long++;if(3n*(E-A)**2n<=2n*E**2n){guaranteed++;assert(crossing);}}
  examples++;
}
for(let n=3;n<=6;n++){
  const D=Array(n).fill(0);
  function fill(i){if(i===n){check(D);return;}for(let m=1;m<(1<<i);m++){D[i]=m;fill(i+1);}}
  fill(2);
}
let seed=529;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
for(let k=0;k<400;k++){const n=7+rng(5),D=[0,0];for(let i=2;i<n;i++){let S=0;for(let j=0;j<i;j++)if(rng(4)===0)S|=1<<j;D.push(S||1<<rng(i));}check(D);}
console.log({examples,long,guaranteed,rankCases,certifiedPairs});
