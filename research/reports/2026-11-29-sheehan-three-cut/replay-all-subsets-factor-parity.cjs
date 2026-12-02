'use strict';
console.log(((trials=5) => {
const cyc=P=>P.map((u,i)=>[u,P[(i+1)%P.length]]);
const K=(u,v,n)=>Math.min(u,v)*n+Math.max(u,v);
const allPart=(U)=>{if(!U.length)return [[]];const a=U[0],out=[];
 for(let j=1;j<U.length;j++)for(let k=j+1;k<U.length;k++)for(const B of allPart(U.filter((_,i)=>i!==0&&i!==j&&i!==k)))out.push([[a,U[j],U[k]],...B]);
 return out;
};
function test(B,n,fixed=false){
 const C=cyc(Array.from({length:n},(_,i)=>i)),F=B.flatMap(cyc),G=[...C,...F],ew=G.map(e=>K(...e,n));
 if(new Set(ew).size!==2*n)return null;
 const A=Array.from({length:n},()=>[]),rows=new Int8Array(n*n).fill(-1),bidx=new Int8Array(n),fInfo=[];
 B.forEach((q,i)=>q.forEach((u)=>{bidx[u]=i}));
 G.forEach(([u,v],i)=>{A[u].push(v);A[v].push(u);rows[K(u,v,n)]=i;
  if(i>=n)fInfo.push({u,v,i,bi:bidx[u]});
 });
 let Hs=[];const path=[0],full=(1<<n)-1;
 function walk(u,seen){
  if(seen===full){if(path[1]<u&&A[u].includes(0)){
   let used=0;for(const [u,v] of cyc(path))used|=1<<rows[K(u,v,n)];
   const seenV=new Set(),groups=Array.from({length:n},()=>[]),opp=new Int8Array(2*n).fill(-1),cls=new Int8Array(2*n).fill(-1);let k=0;
   G.forEach(([u,v],i)=>{if(!(used>>i&1)){groups[u].push(v);groups[v].push(u)}});
   for(let v=0;v<n;v++)if(!seenV.has(v)){let p=-1,x=v;do{seenV.add(x);const y=groups[x].find(z=>z!==p),i=rows[K(x,y,n)];
     cls[i]=k;opp[i]=+(G[i][1]!==y);p=x;x=y;
   }while(x!==v);k++;}
   Hs.push({used,k,opp,cls});
  }return}
  for(const v of A[u])if(!(seen>>v&1)){path.push(v);walk(v,seen|1<<v);path.pop();}
 }
 walk(0,1);
 if(fixed){
 const s=0,r=1,w=3,x=rows[K(s,r,n)],y=rows[K(s,w,n)];
 const tests=[false,true].map(exclude=>{
  const allowed=fInfo.filter(e=>e.bi!==bidx[s]&&(!exclude||e.u!==r&&e.v!==r));
  let total=0;
  for(const t of Hs)if((t.used>>x&1)^(t.used>>y&1)){
   const e=(t.used>>x&1)?y:x,root=t.cls[e],base=t.opp[e]^+(G[e][1]!==s),m=Array.from({length:t.k},()=>[0,0]);
   for(const q of allowed)if(!(t.used>>q.i&1))m[t.cls[q.i]][t.opp[q.i]]++;
   let prod=1;for(let i=0;i<m.length;i++)prod*=i===root?2**m[i][base]:2**m[i][0]+2**m[i][1]-2;
   total+=prod;
  }return total;
 });
 if(tests[0]!==295||tests[1]!==113)throw Error("all subsets parity count "+tests);
 return tests;
}
let evenBad=0,tot=0;
 for(let s=0;s<n;s++)for(const r of [A[s][0],A[s][1]])for(const w of A[s].slice(2)){
  const x=rows[K(s,r,n)],y=rows[K(s,w,n)],eligible=fInfo.filter(e=>e.bi!==bidx[s]&&e.u!==r&&e.v!==r);
  const Cands=Hs.filter(z=>Boolean((z.used>>x&1)^(z.used>>y&1)));
  for(let bits=0;bits<1<<B.length;bits++){
    let p=0;
    for(const t of Cands){
     const e=(t.used>>x&1)?y:x,root=t.cls[e],base=t.opp[e]^+(G[e][1]!==s);
     const filters=Array(t.k).fill(0);
     for(const q of eligible)if(!(t.used>>q.i&1))filters[t.cls[q.i]]|=1<<((bits>>q.bi&1)^t.opp[q.i]);
     if(filters.some((f,i)=>i===root?Boolean(f>>base&1):f===0||f===3))continue;
     p^=1;
    }
    if(p===0)evenBad++;
    tot++;
  }
 }
 return {n,B,cycles:Hs.length,evenBad,tot};
}
let tests=allPart([0,1,2,3,4,5,6,7,8]).map(F=>test(F,9)).filter(Boolean),neg=tests.filter(t=>!t.evenBad);
let seed=8129061;const rnd=k=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%k;};
for(let j=0;j<trials;j++){
 const n=12,U=Array.from({length:n},(_,i)=>i);let t;
 for(let h=0;h<1000;h++){
  for(let v=n-1;v>0;v--){let i=rnd(v+1);[U[i],U[v]]=[U[v],U[i]];}
  t=test(Array.from({length:n/3},(_,i)=>U.slice(3*i,3*i+3)),n);if(t)break;
 }
 if(t){tests.push(t);if(!t.evenBad)neg.push(t)}
}
return {fixedGood:test([[0,3,6],[1,4,7],[2,5,8]],9,true),cases:tests.length,total:tests.reduce((a,x)=>a+x.tot,0),negative:neg,min:Math.min(...tests.map(x=>x.evenBad)),examples:tests.slice(0,4)};
})(15));
