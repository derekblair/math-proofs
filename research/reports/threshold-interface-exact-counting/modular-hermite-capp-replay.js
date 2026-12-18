
"use strict";
const ck=(z,m)=>{if(!z)throw Error(m);};
const pop=x=>{let t=0;for(;x;x&=(x-1))++t;return t;};
const v2=x=>{let p=1;while(x%2===0){x/=2;p*=2;}return p;};
const bc=(n,j)=>{let y=1n;for(let i=1;i<=j;i++)y=y*BigInt(n-i+1)/BigInt(i);return y;};
let rng=7321504;
const rnd=n=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return (rng>>>10)%n;};
let pairs=0,cells=0,probes=0,votes=0,coefs=0;
for(let trial=0;trial<32;trial++){
 const Q=[2+rnd(23),2+rnd(23),2+rnd(23)].map(q=>[q,1+rnd(3)]);
 const P=Math.max(...Q.map(([q])=>q)), a=Math.max(...Q.map(([q])=>v2(q)));
 const K=Q.reduce((x,[q,k])=>x+k,0),L=2*K*P+1;
 const W=Q.flatMap(([q,k])=>{let u=q/v2(q),t=Math.ceil(L/u);if(!(t%2))++t;
   ck(t*u>=L&&t*u<=L+2*P&&(a*t*u)%q===0,"weight");
   return Array(k).fill(a*t*u);
 });
 const n=K-1,wj=W[n],C=wj*(n+1), j=n>>1, threshold=a*(j+1)*L+C;
 const full=[new Map,new Map];
 let p0=0n,p1=0n;
 for(let x=0;x<1<<n;x++){
  const c=pop(x), v=c&1;
  const part=W.slice(0,n).reduce((s,w,i)=>s+w*((x>>i)&1),0);
  let rawParity=0;
  for(let h=1;h<=n;h++)rawParity+=h%2?+(c>=h):-+(c>=h);
  ck(rawParity===v,"parity gate");
  for(let d=0;d<2;d++){
   const actual=part+wj*(v^d)+C,m=c+(v^d);++cells;
   ck(actual-C>=a*m*L&&actual-C<=a*m*(L+2*P),"slab");
   let signed=0,negative=0;
   for(let h=1;h<=n;h++){
    const term=(h%2?1:-1)*(d?-1:1);
    if(term<0){signed+=+(c<h);negative++;}
    else signed+=+(c>=h);
   }
   const circuit=part+wj*(signed+d)+(C-wj*negative);
   ck(actual===circuit,"unit-weight score");++votes;
   full[d].set(actual,(full[d].get(actual)||0n)+1n);
   if(actual>=threshold){if(d===0)++p0;else ++p1;}
  }
 }
 ck(p0-p1===bc(n,j)||p1-p0===bc(n,j),"exact CDF gap");
 for(const [q,r] of Q)for(let h=0;h<r;h++){
  const g=[Array(q).fill(0n),Array(q).fill(0n)];
  for(let side=0;side<2;side++)for(const [z,c] of full[side])g[side][z%q]+=c*(BigInt(z)**BigInt(h));
  for(let z=0;z<q;z++){ck(g[0][z]===g[1][z],"exact probe");++probes;}
 }
 let d=new Map([[0,1n]]);
 for(const w of W){let next=new Map(d);for(const [i,z] of d)next.set(i+w,(next.get(i+w)||0n)-z);d=next;}
 for(const [i,z] of d){
  ck((full[0].get(i+C)||0n)-(full[1].get(i+C)||0n)===z,"signed polynomial");++coefs;
 }
 ++pairs;
}
console.log(JSON.stringify({pairs,cells,probes,votes,coefs}));
