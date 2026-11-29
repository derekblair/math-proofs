function dp(p,L,C){
 const q=L.length,d=Array.from({length:q+1},()=>Array(q+1).fill(0n));
 const inv=[];p.forEach((x,i)=>inv[x]=i);
 for(let hi=0;hi<q;hi++){
  const ends=Array(q+1).fill(0n);
  for(let lo=0;lo<=hi;lo++)for(let ylo=0;ylo<q;ylo++){
   let Z=0n,B=0n, S=[];
   for(let y=ylo;y<q;y++){
    let x=inv[y];if(x<lo||x>hi)continue;
    let xmax=x,n=0;Z+=L[x];
    while(S.length&&S.at(-1)[0]>x){let [w,v]=S.pop();xmax=Math.max(xmax,w);B-=v;n++;}
    let v=n?1n:C[x];B+=v;S.push([xmax,v]);
    let score=Z+B+d[lo][ylo];if(score>ends[y+1])ends[y+1]=score;
   }
  }
  for(let j=1;j<=q;j++)d[hi+1][j]=[d[hi][j],d[hi+1][j-1],ends[j]].reduce((a,b)=>a>b?a:b);
 }
 let z=d[q][q]-L.reduce((a,b)=>a+b,0n);return z>1n?z:1n;
}
function brute(p,L,C){
 let q=p.length, best=1n;
 for(let m=0;m<1<<q;m++){
  let z=0n,rest=m;
  for(let i=0;i<q;i++)if(!(m>>i&1))z-=L[i];
  while(rest){
   let root=31-Math.clz32(rest&-rest), S=[root];rest^=1<<root;
   for(let j=0;j<S.length;j++)for(let k=0;k<q;k++)if(rest>>k&1){let u=S[j];if((u-k)*(p[u]-p[k])<0){rest^=1<<k;S.push(k)}}
   z+=S.length===1?C[root]:1n;
  }
  if(z>best)best=z;
 }
 return best;
}
let seed=3847;function rng(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>7)%m}
for(let t=0;t<4500;t++){
 const q=1+rng(10),p=Array.from({length:q},(_,i)=>i);
 for(let i=q-1;i>=1;i--){let j=rng(i+1);[p[i],p[j]]=[p[j],p[i]]}
 const L=Array.from({length:q},()=>BigInt(1+rng(60))),C=L.map(v=>BigInt(1+rng(Number(v))));
 if(t%23===0)L[0]*=10n**100n;
 const a=dp(p,L,C),b=brute(p,L,C);if(a!==b)throw Error(JSON.stringify({t,p,a:String(a),b:String(b)}));
}
console.log(JSON.stringify({instances:4500,method:'exact BigInt; compressed dimension-two stack/DP against every surviving subset'}));