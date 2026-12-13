function compressed(a){
  const q=a.length, C=[];
  const minima=[...new Set(a.map(x=>x[0]))], maxima=[...new Set(a.map(x=>x[1]))];
  for(let [l,r,n,c] of a) C.push([l,r,n+c]);
  for(const lo of minima)for(const hi of maxima){
    let S=a.filter(([l,r])=>lo<=l&&r<=hi).sort((x,y)=>x[0]-y[0]||x[1]-y[1]);
    if(S.length<2||S[0][0]!==lo)continue;
    let reach=S[0][1],v=1n,ok=true;
    for(let [l,r,n] of S){if(l>reach){ok=false;break}reach=Math.max(reach,r);v+=n}
    if(ok&&reach===hi) C.push([lo,hi,v]);
  }
  C.sort((x,y)=>x[1]-y[1]||x[0]-y[0]);
  const F=[0n];for(let j=0;j<C.length;j++){let [l,r,v]=C[j],i=j;while(i&&C[i-1][1]>=l)i--;let w=F[i]+v;F.push(F[j]>w?F[j]:w);}
  let z=F.at(-1)-a.reduce((s,x)=>s+x[2],0n);
  return z>1n?z:1n;
}
function brute(a){
  let q=a.length, best=1n;
  for(let m=0;m<1<<q;m++){
    let z=0n,rest=m;
    for(let i=0;i<q;i++)if(!(m>>i&1))z-=a[i][2];
    while(rest){
      let root=31-Math.clz32(rest&-rest), S=[root];rest^=1<<root;
      for(let j=0;j<S.length;j++)for(let k=0;k<q;k++)if(rest>>k&1){
        const x=a[S[j]],y=a[k];if(x[0]<=y[1]&&y[0]<=x[1]){rest^=1<<k;S.push(k)}
      }
      z+=S.length===1?a[root][3]:1n;
    }
    if(z>best)best=z;
  }
  return best;
}
let seed=3847;function rng(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>7)%m}
for(let t=0;t<4000;t++){
 const a=Array.from({length:1+rng(9)},()=>{let l=rng(14),r=l+rng(10),nb=BigInt(1+rng(60)),c=BigInt(1+rng(Number(nb)));return [l,r,t%25?nb:nb*10n**100n,c]});
 if(brute(a)!==compressed(a))throw Error('interval scheduling mismatch '+t);
}
console.log(JSON.stringify({instances:4000,method:'exact BigInt; singleton/degenerate/endpoint-tied ranges allowed'}));