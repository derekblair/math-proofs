"use strict";
const assert=require("node:assert/strict");
let seed=0x0e1be530;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>12)%n;}
function forms(B){
 const f=[];
 for(const t of [-3n,-2n,-1n])f.push({sgn:1n,t,a:w=>w>>BigInt(B)});
 for(let l=1;l<=B;l++)for(const r of [2n,3n])f.push({sgn:-1n,t:-4n+r,a:w=>4n*(w>>BigInt(l))+((w>>BigInt(l-1))&1n)});
 return f;
}
function mobius(F,r){const c=F.slice();for(let j=0;j<r;j++)for(let s=0;s<(1<<r);s++)if(s>>j&1)c[s]-=c[s^(1<<j)];return c;}
let inst=0,terms=0,pred=0,selected=0;
for(let t=0;t<100;t++){
 const n=2+t%2,r=1+t%4,B=2+t%3,L=2**B-1,M=1n<<BigInt(B+8);
 const E=Array.from({length:r},()=>Array.from({length:3},()=>Array.from({length:n*n},()=>BigInt(rng(2*L+1)-L))));
 const F=Array.from({length:1<<r},()=>BigInt(rng(2))),cs=mobius(F,r),basis=forms(B);
 const rows=[];
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)for(let z=0;z<n;z++){
  const row=E.map(e=>[e[0][x*n+y],e[1][y*n+z],e[2][z*n+x]]);
  const sig=row.reduce((s,v,i)=>s|((v[0]+v[1]+v[2]<0n?1:0)<<i),0);
  rows.push({row,val:F[sig],pre:row.map(v=>basis.map(f=>f.a(v[0])+f.a(v[1])+f.a(v[2])-f.t))});
 }
 let total=0n;
 for(let s=0;s<(1<<r);s++){
  if(!cs[s])continue;
  const S=Array.from({length:r},(_,i)=>i).filter(i=>s>>i&1);
  function visit(j,idx,sgn){
   if(j<S.length){for(let b=0;b<basis.length;b++)visit(j+1,[...idx,b],sgn*basis[b].sgn);return;}
   let hits=0n;
   for(const row of rows){
    let pack=0n,pow=1n,all=true,ed0=0n,ed1=0n,ed2=0n;
    for(let p=0;p<S.length;p++){
     const a=row.pre[S[p]][idx[p]],ff=basis[idx[p]],ww=row.row[S[p]];
     assert.equal(a>-M/2n&&a<M/2n,true);
     all=all&&a===0n;pack+=pow*a;
     ed0+=pow*ff.a(ww[0]);ed1+=pow*ff.a(ww[1]);ed2+=pow*(ff.a(ww[2])-ff.t);
     pow*=M;
    }
    assert.equal(pack===0n,all);assert.equal(pack,ed0+ed1+ed2);
    const det=BigInt(pack<1n)-BigInt(pack<0n);
    assert.equal(det,BigInt(all));hits+=det;pred++;
   }
   terms++;total+=cs[s]*sgn*hits;
  }
  visit(0,[],1n);
 }
 const want=rows.reduce((a,x)=>a+x.val,0n);assert.equal(total,want);selected+=Number(total);inst++;
}
console.log(JSON.stringify({inst,terms,pred,selected}));
