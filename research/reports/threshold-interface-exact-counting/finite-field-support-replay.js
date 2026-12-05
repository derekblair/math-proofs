'use strict';
// GF(2^8) with AES's irreducible polynomial. This tests weighted coefficient
// assembly exactly, not the asymptotic triangle counter or the PIT bound.
function mul(a,b){let r=0;while(b){if(b&1)r^=a;b>>=1;a=(a<<1)^((a&128)?283:0);}return r;}
let state=6719137;const rng=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n;};
let cases=0,checks=0,innerCoefficients=0,cancellations=0,nonzero=0;
for(let t=0;t<160;t++){
 const b=1+rng(3), N=1<<b,n=3*b,r=2+rng(7),M=2+rng(18);
 const sq=Array.from({length:r},()=>Array.from({length:n},(_,i)=>Array.from({length:n-i},()=>BigInt(rng(21)-10))));
 const offsets=Array.from({length:r},()=>BigInt(rng(21)-10));
 const terms=Array.from({length:M},()=>[...new Set(Array.from({length:rng(5)},()=>rng(r)))]);
 const gate=(h,x)=>{let w=offsets[h];for(let i=0;i<n;i++)if(x>>i&1)for(let j=i;j<n;j++)if(x>>j&1)w+=sq[h][i][j-i];return w>0n;};
 const evals=Array.from({length:1<<n},(_,x)=>Array.from({length:r},(_,h)=>gate(h,x)));
 const F=evals.map(g=>terms.reduce((v,term)=>v^(+term.every(h=>g[h])),0));
 const tag=Array.from({length:n},()=>rng(256));
 const mon=(x,o)=>{let q=1;for(let i=0;i<b;i++)if(x>>i&1)q=mul(q,tag[o+i]);return q;};
 const tags=[0,b,2*b].map(o=>Array.from({length:N},(_,x)=>mon(x,o)));
 let direct=0;
 for(let i=0;i<N;i++)for(let k=0;k<N;k++)for(let j=0;j<N;j++){
   const x=i|(k<<b)|(j<<(2*b));
   if(F[x])direct^=mul(mul(tags[0][i],tags[1][k]),tags[2][j]);
   checks++;
 }
 let factored=0;
 for(const term of terms)for(let i=0;i<N;i++)for(let j=0;j<N;j++){
   const coeff=Array(8).fill(0);
   for(let k=0;k<N;k++)if(term.every(h=>evals[i|(k<<b)|(j<<(2*b))][h])){
      for(let q=0;q<8;q++)coeff[q]+=(tags[1][k]>>q)&1;
      innerCoefficients+=8;
   }
   const v=coeff.reduce((x,z,h)=>x^((z&1)<<h),0);
   factored^=mul(mul(tags[0][i],v),tags[2][j]);
 }
 if(factored!==direct)throw Error('weighted polynomial mismatch');
 if(!F.some(Boolean)&&factored)throw Error('false positive');
 if(direct)nonzero++;
 if(F.some(Boolean)&&F.reduce((a,b)=>a^b,0)===0&&direct!==0)cancellations++;
 cases++;
}
if(!cancellations)throw Error('expected parity cancellations');
console.log(JSON.stringify({cases,checks,innerCoefficients,nonzero,cancellations}));