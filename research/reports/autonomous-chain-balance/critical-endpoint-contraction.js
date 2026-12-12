'use strict';
(function() {
const assert = require('node:assert/strict');
function count(m, M, lo, extra=[]) {
 const lengths=[M,m,m], hi=M+1-lo;
 const base = [[], [], []];
 for(let c=0;c<3;c++)for(let i=1;i<=lengths[c];i++)base[c][i]=[];
 base[1][1].push([0,lo]); base[0][hi].push([2,m]);
 for(const [u,i,v,j] of extra)base[v][j].push([u,i]);
 const data = new Map([[0, 1n]]), S=m+1, Q=S*S;
 for(let a=0;a<=M;a++)for(let x=0;x<=m;x++)for(let y=0;y<=m;y++){
  const pos=[a,x,y], k=a*Q+x*S+y, w=data.get(k);
  if(!w)continue;
  for(let c=0;c<3;c++)if(pos[c]<lengths[c] && base[c][pos[c]+1].every(([u,i])=>pos[u]>=i)){
   let j=k+[Q,S,1][c];data.set(j,(data.get(j)||0n)+w);
  }
 }
 return data.get(M*Q+m*S+m)||0n;
}
const M=205,m=9,lo=90; const T=count(m,M,lo);
function slot(c,j){let a=0,b=M+1;while(b-a>1){const k=(a+b)>>1; const w=2n*count(m,M,lo,[[0,k,c,j]])-T;
 if(w===0n)throw Error('tie');if(w>0n)a=k;else b=k;}return a;}
const X=Array.from({length:m},(_,i)=>slot(1,i+1)),Y=Array.from({length:m},(_,i)=>slot(2,i+1));
const before=(u,i,v,j)=>2n*count(m,M,lo,[[u,i,v,j]])>T;
assert(X.every((x,k)=>!k||X[k-1]<x)&&Y.every((y,k)=>!k||Y[k-1]<y));
assert(Y[7]<X[0]&&X[0]<Y[8]&&Y[8]<X[1]);
assert(before(2,8,1,1)&&before(1,1,2,9)&&before(2,9,1,2));
const total=count(9,205,90), r=count(9,205,90,[[2,9,1,1]]), l=count(9,205,90,[[0,103,1,1]]), q=count(9,205,90,[[2,9,0,103]]);
assert.deepEqual([total,r,l,q],[234905028726770229262050460n,78383870920494319995202531n,78255692320220674159960085n,78255692320220674159960085n]);
assert(3n*r>total&&2n*r<total&&3n*l<total&&3n*q<total);
let cases=0;
for(let a=0;a<=9;a++)for(let c=a;c<=10;c++)for(let b=a+1;b<=13;b++)for(let d=Math.max(b,c+1);d<=14;d++){
 const A=b-a,B=d-c,h=Math.max(0,b-c),num=h*h;
 for(let z=0;z<=15;z++){
  const s=Math.max(0,Math.min(A,b-z)),t=Math.max(0,Math.min(B,z-c));
  assert(s*B+t*A>=num);
  if(c<z&&z<b&&(a<c||b<d))assert(s*B+t*A>num);
  cases++;
 }
}
console.log({total:String(total),outer:String(r),short:String(l),geometryChecks:cases});

function exactTripleAudit() {
 let weak=0,strong=0,monotone=0, instances=0, transitiveMajority=0;
 let seed=883291;
 const rand=()=>((seed^=seed<<13, seed^=seed>>>17,seed^=seed<<5,seed>>>0)/4294967296);
 for(let n=3;n<=8;n++) {
  const edges=[];for(let b=1;b<n;b++)for(let a=0;a<b;a++)edges.push([a,b]);
  const exhaustive=n<=5, trials=exhaustive?(1<<edges.length):2300;
  for(let j=0;j<trials;j++){
   const P=Array(n).fill(0),U=Array(n).fill(0),p=.08+.72*rand();
   edges.forEach(([a,b],i)=>{if(exhaustive?((j>>i)&1):(rand()<p))P[b]|=1<<a;});
   for(let b=0;b<n;b++)for(let a=0;a<b;a++)if(P[b]&(1<<a))P[b]|=P[a];
   for(let b=0;b<n;b++)for(let a=0;a<b;a++)if(P[b]&(1<<a))U[a]|=1<<b;
   const F=(1<<n)-1, C=Array.from({length:n},()=>Array(n).fill(0));let E=0;
   function visit(mask, word){
    if(mask===F){E++;for(let k=0;k<n;k++)for(let l=k+1;l<n;l++)C[word[k]][word[l]]++;return;}
    for(let i=0;i<n;i++)if(!(mask&(1<<i))&&(mask&P[i])===P[i])visit(mask|(1<<i),[...word,i]);
   }
   visit(0,[]);instances++;
   const dom=(a,b)=>(P[a]&P[b])===P[a]&&(U[a]&U[b])===U[b];
   const inc=(a,b)=>!((P[b]&(1<<a))||(P[a]&(1<<b)));
   for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b&&dom(a,b)&&inc(a,b))for(let z=0;z<n;z++)if(z!==a&&z!==b){
    assert(2*C[b][a]<=C[z][a]+C[b][z]);weak++;
    assert(C[b][z]<=C[a][z]);monotone++;
    if(inc(z,a)&&inc(z,b)&&(P[a]!==P[b]||U[a]!==U[b])){
      assert(2*C[b][a]<C[z][a]+C[b][z]);
      assert(C[b][z]<C[a][z]);strong++;
    }
   }
   const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>C[b][a]-C[a][b]);
   if(order.some((a,i)=>order.slice(i+1).some(b=>C[a][b]*2<=E)))continue;
   transitiveMajority++;
   const best=Math.max(...order.flatMap((a,i)=>order.slice(i+1).map(b=>C[b][a])));
   if(!best)continue;
   for(let i=0;i<n;i++)for(let k=i+2;k<n;k++)if(C[order[k]][order[i]]===best)
    for(let j=i+1;j<k;j++)for(const [a,b] of [[order[i],order[j]],[order[j],order[k]],[order[i],order[k]]]){
      assert(!dom(a,b)&&!dom(b,a));
    }
  }
 }
 console.log({instances,transitiveMajority,weak,strong,monotone});
}
exactTripleAudit();
})();
