function batched(P,L){
 const q=L.length, N=L.reduce((a,b)=>a+b,0n);
 const top=[],low=[],cov=P.map((row,i)=>row.map((r,j)=>r&&!row.some((z,k)=>z&&P[k][j])?j:-1).filter(j=>j>=0));
 for(let i=q-1;i>=0;i--){low[i]=cov[i].reduce((z,j)=>z>top[j]+1n?z:top[j]+1n,0n);top[i]=low[i]+L[i]-1n;}
 const memo=new Map(), sign=(a,b)=>a>b?1:a<b?-1:0;
 function rank([i,h],[j,k]){
  if(h!==k)return sign(h,k);if(i===j)return 0;
  let key=i*q+j;if(memo.has(key))return memo.get(key);
  let b=low[i]>low[j]?low[i]:low[j];
  const sig=(i)=>b>low[i]?[[i,b-1n]]:cov[i].map(j=>[j,top[j]]).sort((x,y)=>rank(y,x));
  let a=sig(i), d=sig(j),z=0;
  for(let k=0;k<Math.min(a.length,d.length)&&!z;k++)z=rank(a[k],d[k]);
  if(!z)z=sign(a.length,d.length)||sign(i,j);
  memo.set(key,z);memo.set(j*q+i,-z);return z;
 }
 const h=top.slice(), out=[];let last=-1, iterations=0;
 const rem=i=>h[i]-low[i]+1n, min=(a,b)=>a<b?a:b;
 const ord=(A)=>A.slice().sort((i,j)=>rank([j,h[j]],[i,h[i]]));
 function emit(w,r=1n){if(r<1n)throw Error('empty');out.push([w,r]);for(let i of w)h[i]-=r;last=w.at(-1);}
 while(true){
  let A=h.map((_,i)=>i).filter(i=>rem(i)>0n&&!P.some((row,j)=>row[i]&&rem(j)>0n));
  if(!A.length)break;if(A.length===1){emit(A,rem(A[0]));continue;}
  let ended=false;
  if(last!==-1){
    const T=ord(A), j=T.find(i=>i!==last&&!P[last][i])??T[0];
    emit([j]);if(rem(j)===0n)continue;
  }
  function one(){let i=ord(A).find(i=>i!==last);emit([i]);if(rem(i)===0n)ended=true;}
  while(!ended){
   if(++iterations>20*q*q+10)throw Error('iteration budget');
   let t=ord(A), i=t[0], H=h[i], T=t.filter(j=>h[j]===H);
   if(T.length>=2){
    let m=T.length,R=T.reduce((r,j)=>min(r,rem(j)-1n),N),w=T.slice();
    if(t[m]!==undefined)R=min(R,H-h[t[m]]);
    if(last===w[0]){[w[0],w[1]]=[w[1],w[0]];if(m>=3)R=min(R,1n);}
    if(!R){for(let j=0;j<m&&!ended;j++)one();if(!ended)throw Error('expected exhaustion');}
    else emit(w,R);
   }else{
    if(last===i){one();continue;}
    let S=h[t[1]], G=H-S,U=t.slice(1).filter(j=>h[j]===S),m=U.length,M=BigInt(m);
    if(G<=M){
     for(let z=0;z<m&&!ended;z++){one();if(ended||h[i]===S)break;one();}
     if(!ended&&h[i]!==S)throw Error('expected catch');
     continue;
    }
    let R=U.reduce((r,j)=>min(r,rem(j)-1n),(rem(i)-1n)/M);
    if(t[m+1]!==undefined)R=min(R,S-h[t[m+1]]);
    if(m>1)R=min(R,(G-M-1n)/(M-1n)+1n);
    if(!R){for(let z=0;z<2*m&&!ended;z++)one();if(!ended)throw Error('expected exhaustion after alternating');}
    else emit(U.flatMap(j=>[i,j]),R);
   }
  }
 }
 return [out,iterations];
}
function make(q,rand){let P=Array.from({length:q},(_,i)=>Array.from({length:q},(_,j)=>i<j&&!!rand(2)));for(let k=0;k<q;k++)for(let i=0;i<q;i++)for(let j=0;j<q;j++)P[i][j] ||= P[i][k]&&P[k][j];return P;}
function score(P,L,W){
 const n=L.reduce((a,b)=>a+b,0n),r=L.map(()=>0n), C=(i,j)=>i===j||P[i][j];
 let b=0n,last=-1;
 for(const [w,e] of W){
  for(let z=0;z<w.length;z++){
   let i=w[z];
   if(P.some((row,j)=>row[i]&&r[j]!==L[j]))throw Error('illegal first');
   if(z&&C(w[z-1],i))b+=e;
  }
  if(e>1n)for(let i of w)if(w.some(j=>P[i][j]))throw Error('illegal repeat');
  if(last!==-1&&C(last,w[0]))b++;
  if(C(w.at(-1),w[0]))b+=e-1n;
  for(let j of w)r[j]+=e;
  last=w.at(-1);
 }
 if(r.some((v,i)=>v!==L[i]))throw Error('bad counts');
 return n-1n-b;
}
function brute(P,L){
 const type=L.flatMap((n,i)=>Array(Number(n)).fill(i)), n=type.length, U=(1<<n)-1;
 const pre=type.map((v,i)=>type.reduce((s,w,j)=>s|((P[w][v]||w===v&&j<i)?1<<j:0),0));
 const D=Array.from({length:U+1},()=>Array(n).fill(-1e5));
 for(let m=0;m<U;m++)for(let j=0;j<n;j++)if(!(m>>j&1)&&(m&pre[j])===pre[j]){
  const row=D[m|1<<j]; if(!m)row[j]=0;
  else for(let i=0;i<n;i++)if(m>>i&1)row[j]=Math.max(row[j],D[m][i]+Number(!(pre[j]>>i&1)));
 }
 return BigInt(Math.max(...D[U]));
}
function cut(P,L){
 let q=P.length,N=L.reduce((a,b)=>a+b),best=1n;
 for(let m=0;m<1<<q;m++){
  let rem=m,z=0n;
  for(let i=0;i<q;i++)if(!(m>>i&1))z-=L[i];
  while(rem){let i=31-Math.clz32(rem&-rem);rem^=1<<i;let c=[i];
    for(let j=0;j<c.length;j++)for(let k=0;k<q;k++)if(rem>>k&1&&!P[c[j]][k]&&!P[k][c[j]]){rem^=1<<k;c.push(k);}
    z+=c.length===1?L[i]:1n;
  }
  if(z>best)best=z;
 }
 return N-best;
}
let seed=2787;function rng(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>7)%m;}
let maxBlocks=0,maxIter=0;
for(let t=0;t<4600;t++){
 const small=t<2400, q=1+rng(small?5:10),P=make(q,rng),
 L=Array.from({length:q},()=>small?BigInt(1+rng(3)):BigInt(1+rng(100))*(1n+10n**BigInt(rng(103))));
 const [W,k]=batched(P,L), s=score(P,L,W);
 const opt=small?brute(P,L):cut(P,L);
 if(s!==opt)throw Error(JSON.stringify({t,q,P,L:L.map(String),s:String(s),opt:String(opt)}));
 maxBlocks=Math.max(maxBlocks,W.length);maxIter=Math.max(maxIter,k);
}
console.log(JSON.stringify({small:2400,huge:2200,maxBlocks,maxIter}));