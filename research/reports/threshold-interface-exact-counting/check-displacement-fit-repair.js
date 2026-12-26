'use strict';
const assert=require("node:assert/strict");
let seed=356223;
function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i)),sum=a=>a.reduce((s,x)=>s+x,0n),dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
const cmp=(a,b)=>a<b?-1:a>b?1:0;
let stats={orthantQueries:0,gramEntries:0,exactFactorEntries:0,badNodes:0,signPairs:0,signBlocks:0,displacementCounts:0,hierarchyCounts:0,fullRankPairs:0,ties:0};
function lb(a,key,compare=cmp){let l=0,r=a.length;while(l<r){const m=(l+r)>>1;if(compare(a[m],key)<0)l=m+1;else r=m;}return l;}
function ub(a,key,compare=cmp){let l=0,r=a.length;while(l<r){const m=(l+r)>>1;if(compare(a[m],key)<=0)l=m+1;else r=m;}return l;}
function dominance(points,queries,field=null){
 const P=points.slice().sort((a,b)=>cmp(b[0],a[0])),X=queries.map((a,i)=>[...a,i]).sort((a,b)=>cmp(b[0],a[0]));
 const ys=[...new Set(P.map(a=>a[1]))].sort(cmp),T=seq(ys.length+1,()=>[0n,0n,0n]),all=[0n,0n,0n],out=[];
 let t=0;
 for(const [x,y,index] of X){
  while(t<P.length&&P[t][0]>=x){
   const p=P[t++],v=field?field(p):[1n,p[2],p[2]**2n];
   for(let j=lb(ys,p[1])+1;j<T.length;j+=j&-j)for(let u=0;u<3;u++)T[j][u]+=v[u];
   for(let u=0;u<3;u++)all[u]+=v[u];
  }
  const ans=all.slice();for(let j=lb(ys,y);j>0;j-=j&-j)for(let u=0;u<3;u++)ans[u]-=T[j][u];
  out[index]=ans;stats.orthantQueries++;
 }
 return out;
}
function model(gates,L,R,lambda=null,mu=null){
 const score=(x,y)=>sum(gates.map(g=>g[0][x]+g[1][y]>=0n?g[2]:0n));
 const W=(x,y)=>lambda===null?1n:lambda[x]-mu[y];
 const T=(x,y)=>W(x,y)*score(x,y);
 function gram(pivot=null){
  const ans=L.map(()=>0n);
  for(const g of gates)for(const h of gates){
   const pts=R.map(y=>[g[1][y],h[1][y],mu===null?0n:mu[y]]);
   const qs=L.map(x=>[-g[0][x],-h[0][pivot===null?x:pivot]]);
   const v=dominance(pts,qs);
   for(let i=0;i<L.length;i++){
    const x=L[i],z=pivot===null?x:pivot;
    const c=lambda===null?v[i][0]:lambda[x]*lambda[z]*v[i][0]-(lambda[x]+lambda[z])*v[i][1]+v[i][2];
    ans[i]+=g[2]*h[2]*c;
   }
  }
  for(let j=0;j<L.length;j++){const x=L[j],z=pivot===null?x:pivot;assert.equal(ans[j],sum(R.map(y=>T(x,y)*T(z,y))));stats.gramEntries++;}
  return ans;
 }
 return {T,score,gram};
}
function det(A){
 const B=A.map(a=>a.slice()),n=B.length;if(!n)return 1n;
 let sign=1n,old=1n;
 for(let i=0;i<n-1;i++){
  let k=i;while(k<n&&!B[k][i])k++;if(k===n)return 0n;
  if(k!==i){[B[i],B[k]]=[B[k],B[i]];sign=-sign;}
  for(let j=i+1;j<n;j++)for(let c=i+1;c<n;c++)B[j][c]=(B[j][c]*B[i][i]-B[j][i]*B[i][c])/old;
  old=B[i][i];
 }
 return sign*B[n-1][n-1];
}
function learn(M,L,R,budget){
 const piv=[],G=[],diag=M.gram(),rowGram=x=>G.map(a=>a[x]);
 let rank=0;
 for(;rank<=budget;rank++){
  const K=piv.map(i=>rowGram(i));const detK=det(K);assert(detK>0n);
  let at=-1;
  for(let x=0;x<L.length;x++){
   const g=rowGram(x);
   const d=det([...K.map((a,i)=>[...a,g[i]]),[...g,diag[x]]]);assert(d>=0n);
   if(d){at=x;break;}
  }
  if(at<0){
   const U=L.map((_,x)=>{const z=rowGram(x);return piv.map((_,j)=>det(K.map((a,i)=>a.map((v,k)=>k===j?z[i]:v))));});
   const V=R.map(y=>piv.map(i=>M.T(L[i],y)));
   for(let i=0;i<L.length;i++)for(let j=0;j<R.length;j++){
    assert.equal(dot(U[i],V[j]),detK*M.T(L[i],R[j]));stats.exactFactorEntries++;
   }
   return {U,V};
  }
  if(rank===budget)return null;
  piv.push(at);G.push(M.gram(L[at]));
 }
 throw Error("budget");
}
function angle(a,b){
 const half=([x,y])=>y>0n||y===0n&&x>=0n?0:1;
 return half(a)-half(b)||cmp(a[1]*b[0],a[0]*b[1]);
}
function count(U,V,sign=1n){
 const R=U[0].length;let ans=0;
 if(R<=2){
  const add=v=>[v[0]??0n,v[1]??0n],V0=V.map(add),B=V0.filter(q=>q[0]||q[1]).sort(angle);
  const zero=V.length-B.length;
  for(const row of U){
   const [x,y]=add(row).map(x=>x*sign);
   if(!x&&!y){ans+=V.length;continue;}
   const a=[y,-x],b=[-y,x],i=lb(B,a,angle),j=ub(B,b,angle);
   ans+=zero+(angle(a,b)<=0?j-i:B.length-i+j);
  }
 }else {
  // Independent literal fallback verifies rank learning beyond the angular case.
  ans=U.reduce((s,u)=>s+V.filter(v=>sign*dot(u,v)>=0n).length,0);
 }
 let literal=0;
 for(const u of U)for(const v of V){const z=sign*dot(u,v);if(z>=0n)literal++;if(!z)stats.ties++;stats.signPairs++;}
 assert.equal(ans,literal);stats.signBlocks++;return ans;
}
function qtree(gates,L,R,k){
 const M=model(gates,L,R),F=learn(M,L,R,k);
 if(F)return count(F.U,F.V);
 stats.badNodes++;
 assert(L.length>1||R.length>1);
 const S=a=>a.length<=1?[a]:[a.slice(0,a.length>>1),a.slice(a.length>>1)];
 return S(L).reduce((s,l)=>s+S(R).reduce((t,r)=>t+qtree(gates,l,r,k),0),0);
}
function displaced(gates,L,R,lambda,mu,k){
 const M=model(gates,L,R,lambda,mu),F=learn(M,L,R,k);
 if(!F)return null;
 const K=[...new Set([...L.map(x=>lambda[x]),...R.map(y=>mu[y])])].sort(cmp);
 const A=L.map((x,i)=>({a:lambda[x],p:F.U[i],x})),B=R.map((y,i)=>({a:mu[y],p:F.V[i],y}));
 function rec(a,b,ks){
  if(!a.length||!b.length)return 0;
  if(ks.length===1)return a.reduce((s,{x})=>s+b.filter(({y})=>M.score(x,y)>=0n).length,0);
  const q=ks.length>>1,v=ks[q],aa=a.filter(x=>x.a<v),ab=a.filter(x=>x.a>=v),
   ba=b.filter(x=>x.a<v),bb=b.filter(x=>x.a>=v),pp=x=>x.map(t=>t.p);
  return (aa.length&&bb.length?count(pp(aa),pp(bb),-1n):0)+
   (ab.length&&ba.length?count(pp(ab),pp(ba)):0)+rec(aa,ba,ks.slice(0,q))+rec(ab,bb,ks.slice(q));
 }
 return rec(A,B,K);
}
function diag(bits){
 const N=1<<bits,h=seq(N,x=>BigInt(x)),u=seq(N,x=>x&1?-1n:1n),one=h.map(()=>0n);
 const v=(t,b)=>[seq(N,x=>BigInt((x&1)===t?0:-1)),seq(N,x=>BigInt((x&1)===b?0:-1)), -4n];
 return [[one,one,2n],v(0,1),v(1,0),[h,h.map(y=>-y),-1n],[h.map(x=>x-1n),h.map(y=>-y),1n]];
}
function hier(bits){
 const N=1<<bits,zero=seq(N,()=>0n),g=[[zero,zero,2n]];
 for(let j=1;j<=bits;j++){
  const a=seq(N,x=>BigInt(x>>(bits-j))),b=a.map(x=>-x);
  const w=(j===bits?1n:(j%2?-2n:2n))-(j%2?2n:-2n);
  g.push([a,b,w],[a.map(v=>v-1n),b,-w]);
 }
 return g;
}
function gf2(a){
 a=a.slice();let r=0;
 for(let i=0;i<a.length;i++){
  const b=1n<<BigInt(i);let j=r;while(j<a.length&&!(a[j]&b))j++;
  if(j===a.length)continue;[a[r],a[j]]=[a[j],a[r]];
  for(let c=r+1;c<a.length;c++)if(a[c]&b)a[c]^=a[r];r++;
 }
 return r;
}

const stats2={weightedMasses:0,nodes:0,rowTests:0,mistakes:0,pruned:0,instances:0,nearFit:0,exactFit:0};
function squared(G,L,R,lambda,mu,U,V,D){
 const rank=U[0].length,out=L.map(()=>0n);
 for(const a of G)for(const b of G){
  const z=dominance(R.map(y=>[a[1][y],b[1][y],mu[y]]),L.map(x=>[-a[0][x],-b[0][x]]));
  for(let i=0;i<L.length;i++){const l=lambda[L[i]];out[i]+=D*D*a[2]*b[2]*(l*l*z[i][0]-2n*l*z[i][1]+z[i][2]);}
 }
 for(const a of G)for(let k=0;k<rank;k++){
  const z=dominance(R.map(y=>[a[1][y],0n,y]),L.map(x=>[-a[0][x],0n]),p=>{
   const j=p[2];return [V[j][k],V[j][k]*mu[j],0n];});
  for(let i=0;i<L.length;i++)out[i]-=2n*D*a[2]*U[L[i]][k]*(lambda[L[i]]*z[i][0]-z[i][1]);
 }
 const H=seq(rank,i=>seq(rank,j=>sum(R.map(y=>V[y][i]*V[y][j]))));
 const T=model(G,L,R,lambda,mu).T;
 for(let i=0;i<L.length;i++){
  const u=U[L[i]];
  out[i]+=sum(u.map((x,j)=>x*dot(H[j],u)));
  assert.equal(out[i],sum(R.map(y=>(D*T(L[i],y)-dot(u,V[y]))**2n)));stats2.weightedMasses++;
 }
 return out;
}
function repair(G,L,R,lambda,mu,U,V,D){
 const model0=model(G,L,R,lambda,mu),score=model0.score;
 const pred=(x,y)=>lambda[x]===mu[y]?score(x,y)>0n:((lambda[x]-mu[y])*dot(U[x],V[y])>=0n);
 const truth=(x,y)=>score(x,y)>0n;
 const literal=L.reduce((s,x)=>s+R.filter(y=>truth(x,y)).length,0);
 let baseline=L.reduce((s,x)=>s+R.filter(y=>pred(x,y)).length,0);
 const total=sum(squared(G,L,R,lambda,mu,U,V,D));let correction=0,mistakes=0;
 function branch(A,B){
  if(!A.length||!B.length)return;stats2.nodes++;stats2.rowTests+=A.length;
  const z=squared(G,A,B,lambda,mu,U,V,D),X=A.filter((x,i)=>z[i]>=D*D);stats2.pruned+=A.length-X.length;
  if(B.length===1){const y=B[0];for(const x of X)if(pred(x,y)!==truth(x,y)){mistakes++;correction+=truth(x,y)?1:-1;}return;}
  const j=B.length>>1;branch(X,B.slice(0,j));branch(X,B.slice(j));
 }
 branch(L,R);assert.equal(baseline+correction,literal);assert(BigInt(mistakes)*D*D<=total);
 stats2.mistakes+=mistakes;stats2.instances++;
 if(total===0n)stats2.exactFit++;else if(total<=5000n)stats2.nearFit++;
}
for(let t=0;t<100;t++){
 const N=1<<(1+rnd(3)),L=seq(N,i=>i),R=L,one=L.map(()=>0n),k=1+rnd(3),D=BigInt(1+rnd(4));
 let G=seq(2+rnd(5),()=>[seq(N,()=>BigInt(rnd(9)-4)),seq(N,()=>BigInt(rnd(9)-4)),2n*BigInt(rnd(9)-4)]);
 G.push([one,one,1n]);
 const lambda=L.map(()=>BigInt(rnd(5)-2)),mu=R.map(()=>BigInt(rnd(5)-2));
 const U=L.map(()=>seq(k,()=>BigInt(rnd(7)-3))),V=R.map(()=>seq(k,()=>BigInt(rnd(7)-3)));
 repair(G,L,R,lambda,mu,U,V,D);
}
for(let h=2;h<=5;h++){
 const N=1<<h,L=seq(N,i=>i),a=L.map(BigInt),O=L.map(()=>0n),u=L.map(i=>i&1?-1n:1n);
 const G=diag(h).map(([l,r,w])=>[l,r,2n*w]);G.push([O,O,1n]);
 const U=L.map(x=>[a[x]*u[x],u[x],a[x],1n]),V=L.map(y=>[4n*u[y],-4n*u[y]*a[y],1n,-a[y]]);
 repair(G,L,L,a,a,U,V,1n);
 const x0=1,y0=0,L0=L.map(x=>BigInt(x===x0?0:-1)),R0=L.map(y=>BigInt(y===y0?0:-1));
 G.push([L0,R0,10n]);repair(G,L,L,a,a,U,V,1n);
}
let separation=0;
for(let h=3;h<=5;h++){
 const N=1<<h,L=seq(N,i=>i),a=L.map(BigInt),O=L.map(()=>0n),u=L.map(i=>i&1?-1n:1n);
 const G=diag(h).slice(0,3).map(([l,r,w])=>[l,r,3n*w/2n]);
 const swapped=L.map(i=>BigInt(i^1)),mr=a.map(i=>-i);
 G.push([swapped,mr,4n],[swapped.map(i=>i-1n),mr,-4n]);
 const U=L.map(x=>[3n*a[x]*u[x],3n*u[x]]),V=L.map(y=>[u[y],-a[y]*u[y]]);
 const B=model(G,L,L,a,a),M=L.map(x=>L.map(y=>B.score(x,y))),T=L.map(x=>L.map(y=>B.T(x,y)));
 const S=M.map(row=>row.map(x=>3n/x));
 assert(det(M)!==0n&&det(T)!==0n&&det(S)!==0n);
 assert.equal(sum(squared(G,L,L,a,a,U,V,1n)),16n*BigInt(N));
 const old=stats2.mistakes;repair(G,L,L,a,a,U,V,1n);assert.equal(stats2.mistakes-old,N);separation++;
}
console.log({...stats2,separation});

