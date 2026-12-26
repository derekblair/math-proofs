'use strict';
// Exact replay of the rank-bucket and fringe identities. This uses direct
// pivots and dot products as small-instance references, not fast preprocessing.
function mulberry(seed) { return () => { let t=seed+=0x6D2B79F5; t=Math.imul(t^(t>>>15),t|1); t^=t+Math.imul(t^(t>>>7),t|61); return ((t^(t>>>14))>>>0); }; }
const rng=mulberry(424812);
let rounds=0, sites=0, literal=0, fringe=0, same=0, far=0, rejected=0, byFirst=0;
for (let sample=0;sample<147;sample++) {
  const n=2+rng()%7,d=1+rng()%8,r=1+rng()%4,L=1+rng()%(2*n+4);
  const W=BigInt(12+rng()%30), scale=1n<<BigInt(rng()%140);
  function value() { return (BigInt(rng()%Number(2n*W+1n))-W)*scale+BigInt(rng()%3); }
  const arrays=(a,b)=>Array.from({length:r},()=>Array.from({length:a},()=>Array.from({length:b},value)));
  const A=arrays(n,d),B=arrays(d,n),C=arrays(n,n);
  const wanted=Array.from({length:n},()=>Array.from({length:n},()=>rng()%4!==0));
  const strict=A.map(()=>Boolean(rng()%2));
  for(let h=0;h<r;h++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(rng()%2===0){const k=rng()%d;C[h][i][j]=A[h][i][k]+B[h][k][j]+BigInt(rng()%3)-1n;}
  const piv=Array.from({length:n*n},()=>null), expected=Array(n*n).fill(0), ans=Array(n*n).fill(0);
  const cols=Array.from({length:r},()=>Array.from({length:d},()=>[0,1].map(()=>Array(d))));
  const width=Math.ceil(2*n/L);
  for(let h=0;h<r;h++)for(let p=0;p<d;p++)for(let f=0;f<2;f++)for(let k=0;k<d;k++){
    const occurrences=[];
    for(let i=0;i<n;i++){occurrences.push({side:0,index:i,val:A[h][i][k]-A[h][i][p]});occurrences.push({side:1,index:i,val:B[h][p][i]-B[h][k][i]});}
    occurrences.sort((u,v)=>u.val<v.val?-1:u.val>v.val?1:u.side!==v.side?(f? v.side-u.side:u.side-v.side):u.index-v.index);
    const left=Array(n),right=Array(n),byL=Array.from({length:L},()=>[]),byR=Array.from({length:L},()=>[]);
    occurrences.forEach(({side,index},t)=>{const b=Math.floor(t/width);(side?right:left)[index]=b;(side?byR:byL)[b].push(index);});
    cols[h][p][f][k]={left,right,byL,byR};
  }
  for(let i=0;i<n;i++)for(let j=0;j<n;j++) {
    if(!wanted[i][j])continue;
    const id=i*n+j;sites++;
    for(let k=0;k<d;k++){literal++;if(A.every((_,h)=>strict[h]?A[h][i][k]+B[h][k][j]<C[h][i][j]:A[h][i][k]+B[h][k][j]<=C[h][i][j]))expected[id]++;}
    const pv=[];
    for(let h=0;h<r;h++){
      let k0=-1,s0=null;
      for(let k=0;k<d;k++){const s=A[h][i][k]+B[h][k][j];if(s<=C[h][i][j]&&(s0===null||s>s0)){k0=k;s0=s;}}
      if(k0===-1) break;
      pv.push([k0,Number(strict[h]&&s0===C[h][i][j])]);
    }
    if(pv.length<r){rejected++;continue;} piv[id]=pv;
    const vec=(k,h)=>{const [p,f]=pv[h];const c=cols[h][p][f][k];return [c.left[i],c.right[j]]};
    // This is the direct dot product of the stated 0/1 outer-pair row
    // and column in coordinates (k,b-vector), exploiting row sparsity.
    for(let k=0;k<d;k++){
      const v=pv.map((_,h)=>vec(k,h));
      if(v.every(([l,r])=>l<r)){ans[id]++;far++;}
      if(v.some(([l,r])=>l===r))same++;
    }
  }
  const seen=new Set();
  for(let h=0;h<r;h++)for(let p=0;p<d;p++)for(let f=0;f<2;f++)for(let k=0;k<d;k++){
    const {byL,byR}=cols[h][p][f][k];
    for(let b=0;b<L;b++)for(const i of byL[b])for(const j of byR[b]){
      fringe++; const id=i*n+j,pv=piv[id];if(pv===null||pv[h][0]!==p||pv[h][1]!==f)continue;
      if(pv.slice(0,h).some(([p0,f0],t)=>{const c=cols[t][p0][f0][k];return c.left[i]===c.right[j];}))continue;
      const key=id*d+k;if(seen.has(key))throw Error('double fringe');seen.add(key);byFirst++;
      if(A.every((_,t)=>strict[t]?A[t][i][k]+B[t][k][j]<C[t][i][j]:A[t][i][k]+B[t][k][j]<=C[t][i][j])) ans[id]++;
    }
  }
  if(ans.some((x,i)=>x!==expected[i]))throw Error('count mismatch '+JSON.stringify({sample,n,d,r,L,ans,expected}));
  rounds++;
}
if(same!==byFirst)throw Error('fringe coverage');
console.log(JSON.stringify({rounds,sites,literal,fringe,far,rejected,byFirst}));