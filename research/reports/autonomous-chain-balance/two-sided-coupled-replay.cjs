// Independent two-sided block factorization: all actual induced tail order types.
const assert=(b,m)=>{if(!b)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i);
function degree(pr){let d=range(pr.length).map(()=>0);for(let j=0;j<pr.length;j++)for(let i=0;i<j;i++)if(!(pr[j]>>i&1)){d[i]++;d[j]++;}return Math.max(0,...d);}
function count(pr,queries){
 const n=pr.length,all=(1<<n)-1,F=new Map([[0,1n]]),st=[0];for(let I of st)for(let i=0;i<n;i++)if(!(I>>i&1)&&!(pr[i]&~I)){let J=I|1<<i;if(!F.has(J)){F.set(J,0n);st.push(J);}F.set(J,F.get(J)+F.get(I));}
 const B=new Map([[all,1n]]);
 for(let k=st.length-2;k>=0;k--){let I=st[k],s=0n;for(let i=0;i<n;i++)if(!(I>>i&1)&&!(pr[i]&~I))s+=B.get(I|1<<i);B.set(I,s);}
 assert(F.get(all)===B.get(0),'state count');
 const C=queries.map(([i,j])=>{let s=0n;for(let I of st)if(!(I>>i&1)&&!(I>>j&1)&&!(pr[j]&~I))s+=F.get(I)*B.get(I|1<<j);return s;});
 return {E:F.get(all),C};
}
function induced(pr,sel){return sel.map(i=>sel.reduce((s,j,k)=>pr[i]>>j&1?s|1<<k:s,0));}
function suffixTypes(pr,k,rev){
 const n=pr.length,all=(1<<n)-1;
 // For left suffix, use the dual natural labels; translate and reverse the sampled prefix.
 let p=pr;if(rev){p=range(n).map(i=>range(n).reduce((s,j)=>j<i&&(pr[n-1-j]>>(n-1-i)&1)?s|1<<j:s,0));}
 let memo=new Map,types=[];function e(I){if(I===all)return 1n;if(memo.has(I))return memo.get(I);let z=0n;for(let j=0;j<n;j++)if(!(I>>j&1)&&!(p[j]&~I))z+=e(I|1<<j);memo.set(I,z);return z;}
 function go(I,a){if(a.length===Math.min(k,n)){types.push({v:rev?a.map(t=>n-1-t).reverse():a,w:e(I)});return;}for(let j=0;j<n;j++)if(!(I>>j&1)&&!(p[j]&~I))go(I|1<<j,a.concat(j));}
 go(0,[]);assert(types.reduce((s,t)=>s+t.w,0n)===e(0),'type weights');return types;
}
let seed=5264;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32};
let stats={posets:0,windows:0,typeProducts:0,pairs:0,crossComparisons:0};
for(let n=6;n<=16;n++)for(let t=0;t<12;t++){
 let pr=range(n).map(()=>0);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(j-i>1+t%3||rng()<0.4)pr[j]|=1<<i|pr[i];let D=Math.max(1,degree(pr));if(D>4)continue;stats.posets++;
 for(let a=1;a<n-1;a++)for(let b=a+Math.max(2,2*D-1);b<n;b++){
  const W=range(b-a).map(i=>i+a),L=range(a),R=range(n-b).map(i=>i+b),qs=[];
  for(let j=a;j<b;j++)for(let i=a;i<j;i++)if(!(pr[j]>>i&1))qs.push([i,j]);
  if(!qs.length)continue;
  for(let i of L)for(let j of R){assert(pr[j]>>i&1,'separated sides');stats.crossComparisons++;}
  const truth=count(pr,qs),A=suffixTypes(induced(pr,L),D,true),B=suffixTypes(induced(pr,R),D,false);
  let E=0n,C=qs.map(()=>0n);
  for(let ll of A)for(let rr of B){
   const ls=ll.v.map(i=>L[i]),rs=rr.v.map(i=>R[i]),z=ls.concat(W,rs),idx=new Map(z.map((v,i)=>[v,i]));
   const p=induced(pr,z);
   for(let i=0;i<ls.length;i++)for(let j=0;j<i;j++)p[i]|=1<<j;
   const start=ls.length+W.length;for(let i=start;i<z.length;i++)for(let j=start;j<i;j++)p[i]|=1<<j;
   const local=count(p,qs.map(([i,j])=>[idx.get(i),idx.get(j)]));
   E+=ll.w*rr.w*local.E;for(let i=0;i<C.length;i++)C[i]+=ll.w*rr.w*local.C[i];stats.typeProducts++;
  }
  assert(E===truth.E,'two-sided total');for(let i=0;i<C.length;i++){assert(C[i]===truth.C[i],'two-sided pair');stats.pairs++;}stats.windows++;
 }
}
console.log(JSON.stringify(stats));