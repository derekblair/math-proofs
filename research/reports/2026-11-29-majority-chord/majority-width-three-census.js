"use strict";

const maxMode = process.argv.includes("--max-labels");

function boundedWidth(P) {
  const n=P.length, I=new Uint16Array(n);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(P[i]&(1<<j))&&!(P[j]&(1<<i)))I[i]|=1<<j;
  let three=false;
  for(let i=0;i<n;i++)for(let m=I[i];m;m&=m-1){
    const j=31-Math.clz32(m&-m), both=I[i]&I[j];
    if(both)three=true;
    for(let k=both;k;k&=k-1)if(both&I[31-Math.clz32(k&-k)])return 4;
  }
  return three?3:2;
}
function analyze(P) {
  const n=P.length, all=(1<<n)-1, suf=new Float64Array(all+1), before=new Float64Array(all+1);
  const order=[], next=new Uint16Array(all+1);
  suf[all]=1;
  function s(I) {
    if(suf[I])return suf[I];
    let add=0;
    for(let m=all^I;m;m&=m-1){
      const b=m&-m, v=31-Math.clz32(b);
      if((P[v]&I)===P[v]){ add|=b;suf[I]+=s(I|b); }
    }
    next[I]=add;order.push(I);
    return suf[I];
  }
  const total=s(0);
  const marg=new Float64Array(n*n);
  before[0]=1;
  for(let t=order.length-1;t>=0;t--){
    const I=order[t];
    for(let m=next[I];m;m&=m-1){
      const b=m&-m,u=31-Math.clz32(b),J=I|b;
      before[J]+=before[I];
      const v=before[I]*suf[J];
      for(let rest=all^J;rest;rest&=rest-1)marg[u*n+31-Math.clz32(rest&-rest)]+=v;
    }
  }
  const scores=Array(n).fill(0);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const f=marg[i*n+j]*2;
    if(f===total)return null;
    scores[f>total?i:j]++;
  }
  const ranking=Array.from({length:n},(_,i)=>i).sort((a,b)=>scores[b]-scores[a]);
  if(ranking.some((v,i)=>scores[v]!==n-i-1))return null;
  let adj=0,best=0, arg=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const val=marg[ranking[j]*n+ranking[i]];
    if(j===i+1)adj=Math.max(adj,val);
    if(val>best){best=val;arg=[ranking[i],ranking[j]];}
  }
  return {total,ranking,adj,best,arg,gap:(best-adj)/total};
}

const rows=Array.from({length:10},()=>({count:0,width3:0,strict:0,nonlocal:0}));let first=null;
function grow(P) {
  const n=P.length;
  if(n){
    const r=rows[n];r.count++;
    if(boundedWidth(P)===3){
      r.width3++;const q=analyze(P);
      if(q){r.strict++;if(q.best>q.adj){r.nonlocal++;first??={P:P.slice(),q};}}
    }
  }
  if(n===9)return;
  const later=Array(n).fill(0), triples=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(P[j]&(1<<i)))later[i]|=1<<j;
  for(let i=0;i<n;i++)for(let x=later[i];x;x&=x-1){
    const j=31-Math.clz32(x&-x);
    for(let y=later[i]&later[j];y;y&=y-1)triples.push((1<<i)|(1<<j)|(y&-y));
  }
  const ideals=new Uint8Array(1<<n);ideals[0]=1;
  for(let m=0;m<(1<<n);m++){
    if(m){
      const j=31-Math.clz32(m),rest=m^(1<<j);
      if(!ideals[rest] || (P[j]&rest)!==P[j])continue;
      ideals[m]=1;
    }
    if(triples.some(t=>!(t&m)))continue;
    if(n && !(m&(1<<(n-1))) && (maxMode ? P[n-1]<m : P[n-1]>m))continue;
    P.push(m);grow(P);P.pop();
  }
}
grow([]);
const expected = [[0,0,0,0],[1,0,0,0],[2,0,0,0],[6,1,0,0],[24,10,0,0],[118,76,20,0],[677,545,236,0],[4374,3945,2158,0],[31005,29575,18172,0],[236559,231697,154506,0]];
const expectedReverse = [[0,0,0,0],[1,0,0,0],[2,0,0,0],[6,1,0,0],[26,10,0,0],[156,98,24,0],[1198,967,466,0],[11223,10244,6413,0],[121754,117400,83469,0],[1479144,1459051,1131719,0]];
const actual = rows.map(r => [r.count,r.width3,r.strict,r.nonlocal]);
if (JSON.stringify(actual)!==JSON.stringify(maxMode ? expectedReverse : expected) || first!==null) throw Error("census checksum");
console.log({ rows, first });
