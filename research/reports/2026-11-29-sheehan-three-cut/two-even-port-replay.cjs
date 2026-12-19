'use strict';
const assert=require('node:assert/strict');
let seed=0x9172f43, rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
const ek=(a,b)=>a<b?a+','+b:b+','+a;
function walk(n,eds,s,t,mode){
 const g=Array.from({length:n},()=>[]);eds.forEach(([a,b],i)=>{g[a].push([b,i]);g[b].push([a,i])});
 let cnt=0, use=Array(eds.length).fill(0), path=[];
 const dfs=(v,S,k)=>{if(k===n){if(mode==='cycle'){for(const [w,i] of g[v])if(w===s&&path[0]<i){cnt++;use[i]++;for(const j of path)use[j]++}}else if(v===t){cnt++;for(const j of path)use[j]++}return} 
 for(const [w,i] of g[v])if(!(S&(1<<w))&&(mode==='cycle'||w!==t||k===n-1)){path.push(i);dfs(w,S|(1<<w),k+1);path.pop()}};
 dfs(s,1<<s,1);return{cnt,use};
}
function pstates(n,eds,s,t){
 const g=Array(n).fill(0);for(const [a,b] of eds){g[a]|=1<<b;g[b]|=1<<a}let full=(1<<n)-1,dp=new Map();
 function f(v,S){if(v===t)return +(S===full);let h=S*n+v;if(dp.has(h))return dp.get(h);let k=0,a=g[v]&~S;while(a){let b=a&-a;a^=b;k+=f(31-Math.clz32(b),S|b)}dp.set(h,k);return k}
 return f(s,1<<s)
}
let common=0, total=0, paths=0, unique=0, six=0, all=[], fixture=null, augChecks=0, edgeChecks=0;
for(let n=8;n<=18;n+=2){
 let ncases=0,nu=0,lo=Infinity;
 let red=Array.from({length:n},(_,i)=>[i,(i+1)%n]);const rs=new Set(red.map(([a,b])=>ek(a,b)));
 for(let trial=0;trial<900;trial++){
 const p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rng(i+1);[p[i],p[j]]=[p[j],p[i]]}
 const a=3+2*rng((n-4)/2), blocks=[p.slice(0,a),p.slice(a)];
 if(blocks.some(L=>L.some((v,i)=>rs.has(ek(v,L[(i+1)%L.length])))))continue;
 const u=blocks[0][0],v=blocks[1][0], off=[];
 for(const L of blocks){off.push([L[0],L[1]],[L[0],L[L.length-1]]);for(let j=2;j<L.length-2;j+=2)off.push([L[j],L[j+1]])}
 const clean=red.concat(off),C=walk(n,clean,0,0,'cycle'),P=walk(n,clean,u,v,'path'); 
 for(let w=0;w<n;w++){const a=clean.findIndex(([x,y])=>ek(x,y)===ek(u,w)), b=clean.findIndex(([x,y])=>ek(x,y)===ek(v,w));if(a>=0&&b>=0){assert.equal(P.use[a]+P.use[b],P.cnt);assert.equal(C.use[a]%2,C.use[b]%2);common++}}assert(P.cnt%2===0);assert(C.use.every((c,i)=> (c+P.use[i])%2===0));edgeChecks+=C.use.length;
 assert.equal(pstates(n,clean,u,v),P.cnt);if(total%7===0){const A=walk(n,clean.concat([[u,v]]),0,0,'cycle');assert.equal(A.cnt,C.cnt+P.cnt);assert(A.use.every(c=>c%2===0));augChecks++}
 total++;ncases++;paths+=P.cnt;
 if(C.cnt===1){assert(P.cnt>=6);assert(P.use.slice(n).every(c=>c>=2&&c%2===0));assert(!rs.has(ek(u,v)));unique++;nu++;lo=Math.min(lo,P.cnt);
 if(P.cnt===6){six++;if(!fixture)fixture={n,blocks,u,v,off,clean,C,P}}
 }
 }
 all.push({n,ncases,nu,lo:Number.isFinite(lo)?lo:null});
}
console.log(JSON.stringify({total,paths,common,unique,six,augChecks,edgeChecks,all,fixture}));

{

const assert=require('node:assert/strict');
let seed=0x9172f43, rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
const ek=(a,b)=>a<b?a+','+b:b+','+a;
function walk(n,eds,s,t,mode){
 const g=Array.from({length:n},()=>[]);eds.forEach(([a,b],i)=>{g[a].push([b,i]);g[b].push([a,i])});
 let cnt=0, use=Array(eds.length).fill(0), path=[];
 const dfs=(v,S,k)=>{if(k===n){if(mode==='cycle'){for(const [w,i] of g[v])if(w===s&&path[0]<i){cnt++;use[i]++;for(const j of path)use[j]++}}else if(v===t){cnt++;for(const j of path)use[j]++}return} 
 for(const [w,i] of g[v])if(!(S&(1<<w))&&(mode==='cycle'||w!==t||k===n-1)){path.push(i);dfs(w,S|(1<<w),k+1);path.pop()}};
 dfs(s,1<<s,1);return{cnt,use};
}
function pstates(n,eds,s,t){
 const g=Array(n).fill(0);for(const [a,b] of eds){g[a]|=1<<b;g[b]|=1<<a}let full=(1<<n)-1,dp=new Map();
 function f(v,S){if(v===t)return +(S===full);let h=S*n+v;if(dp.has(h))return dp.get(h);let k=0,a=g[v]&~S;while(a){let b=a&-a;a^=b;k+=f(31-Math.clz32(b),S|b)}dp.set(h,k);return k}
 return f(s,1<<s)
}

const p=[];for(let i=0;i<5;i++){p.push([i,(i+1)%5],[i,5+i],[5+i,5+(i+2)%5])}const pet=p.filter(([a,b])=>a&&b).map(([a,b])=>[a-1,b-1]), tails=[0,3,4];
const perms=(A)=>A.length?A.flatMap((v,i)=>perms(A.filter((_,j)=>j!==i)).map(B=>[v,...B])):[[]];
const fixtures=[];let checks=0;
for(let l=0;l<9;l++)for(let r=0;r<9;r++)for(const R of perms(tails.concat(r))){
const L=tails.concat(l);let cross=L.map((v,i)=>[v,9+R[i]]);if(new Set(cross.map(([a,b])=>ek(a,b))).size<4)continue;
const E=pet.concat(pet.map(([a,b])=>[9+a,9+b]),cross),C=walk(18,E,0,0,'cycle');checks++;
if(C.cnt!==1)continue;
const P=walk(18,E,l,9+r,'path');assert.equal(pstates(18,E,l,9+r),P.cnt);assert(P.cnt>=6);assert(C.use.every((c,i)=> (c+P.use[i])%2===0));
fixtures.push({l,r:9+r,E,C,P});}
const f=fixtures.sort((a,b)=>a.P.cnt-b.P.cnt)[0];assert(f);
const H=f.E.filter((_,i)=>f.C.use[i]);
const R=Array.from({length:18},(_,i)=>i).filter(i=>i!==f.l&&i!==f.r);
const forbid=new Set(f.E.map(([a,b])=>ek(a,b)));

const w=R.map(a=>R.map(b=>a!==b&&!forbid.has(ek(a,b))?pstates(18,f.E,a,b):Infinity));
const memo=new Map();function minc(M){if(!M)return 0;if(memo.has(M))return memo.get(M);const lo=M&-M,a=31-Math.clz32(lo),T=M^lo;let best=Infinity;for(let q=T;q;q&=q-1){const b=q&-q;best=Math.min(best,w[a][31-Math.clz32(b)]+minc(T^b))}memo.set(M,best);return best}
let M=(1<<R.length)-1,cost=minc(M),D=[];
while(M){const lo=M&-M,a=31-Math.clz32(lo),T=M^lo;for(let q=T;q;q&=q-1){const bit=q&-q,b=31-Math.clz32(bit);if(w[a][b]+minc(T^bit)===minc(M)){D.push([R[a],R[b],w[a][b]]);M=T^bit;break}}}
assert.equal(cost,38);const inf=Array.from(w.flat()).filter(x=>x===Infinity).length;
const dist=w.flat().reduce((A,x)=>(A[x]=(A[x]||0)+1,A),{});

const nn=R.length,U=Array(nn+1).fill(0),V=Array(nn+1).fill(0),p2=Array(nn+1).fill(0),way=Array(nn+1).fill(0);
for(let i=1;i<=nn;i++){p2[0]=i;let j0=0,minv=Array(nn+1).fill(Infinity),used=Array(nn+1).fill(false);
do{used[j0]=true;let i0=p2[j0],delta=Infinity,j1=0;for(let j=1;j<=nn;j++)if(!used[j]){let a=w[i0-1][j-1];if(!isFinite(a))a=10000;const cur=a-U[i0]-V[j];if(cur<minv[j]){minv[j]=cur;way[j]=j0}if(minv[j]<delta){delta=minv[j];j1=j}}
for(let j=0;j<=nn;j++){if(used[j]){U[p2[j]]+=delta;V[j]-=delta}else minv[j]-=delta;}j0=j1;
}while(p2[j0]);do{let j1=way[j0];p2[j0]=p2[j1];j0=j1}while(j0)}
assert.equal(checks,1908);assert.equal(fixtures.length,144);assert.equal(f.P.cnt,10);
let independent=0;for(let i=0;i<R.length;i++)for(let j=i+1;j<R.length;j++)if(Number.isFinite(w[i][j])){assert.equal(walk(18,f.E,R[i],R[j],'path').cnt,w[i][j]);independent++}
const dual=U.slice(1).map((x,i)=>x+V[i+1]);assert(w.every((a,i)=>a.every((x,j)=>2*x>=dual[i]+dual[j])));
console.log(JSON.stringify({checks,unique:fixtures.length,twoEvenPaths:f.P.cnt,independent,R,dual,lb:dual.reduce((a,b)=>a+b,0)/2,weightedStates:memo.size,completionCycles:walk(18,f.E.concat(D.map(([a,b])=>[a,b])),0,0,'cycle').cnt,D,cost}));
}
