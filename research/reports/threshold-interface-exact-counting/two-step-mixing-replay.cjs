"use strict";
const assert=require("node:assert/strict");
let seed=0x14f617ff;
const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
const abs=x=>x<0n?-x:x;
const sum=xs=>xs.reduce((a,b)=>a+b,0n);
const dot=(a,v)=>a.reduce((s,x,i)=>s+x*BigInt(v[i]),0n);
const ev=(g,v)=> +(dot(g.a,v)>=g.b);
const pop=v=>v.reduce((a,b)=>a+b,0);
const vec=(n,z)=>Array.from({length:n},(_,i)=>(z>>i)&1);
const rail=g=>[g,1-g,g,1-g];
const read=[2n,-2n,-1n,1n], write=[1n,-1n,2n,-2n];
assert.equal(dot(read,write),0n);
function compile(c,n,D){
 const constId=2*n, starts=[];let w=2*n+1;
 for(const l of c){starts.push(w);w+=l.length;}
 const N=4*w;
 const add=(r,id,a)=>{for(let j=0;j<4;j++)r[4*id+j]+=a*read[j];};
 const R=[];
 for(let i=0;i<w;i++){
   let row=Array(N).fill(0n);
   if(i<=constId) add(row,constId,1n);
   else {
     const l=starts.findLastIndex(s=>s<=i),g=c[l][i-starts[l]];
     g.a.forEach((a,j)=>add(row,(l===0?0:starts[l-1])+j,a));
     add(row,constId,sum(g.a)-2n*g.b+1n);
   }
   assert.equal(sum(row),0n);
   R.push(...write.map(q=>row.map(z=>z*q)));
 }
 const B=R.reduce((b,r)=>{const s=sum(r.map(abs));return b>s?b:s;},0n), K=(D+1n)*(B+1n);
 const M=R.map(r=>r.map(z=>K+z)),th=K*BigInt(N)/2n;
 assert(M.every(r=>sum(r)===2n*th&&r.every(z=>z>0n&&D*abs(z-K)<K)));
 for(let j=0;j<N;j++)assert.equal(M.reduce((s,r)=>s+r[j],0n),2n*th);
 return {R,M,N,w,K,th,starts,constId,out:4*starts.at(-1)};
}
let fixtures=0,slices=0,assignments=0,steps=0,gateChecks=0,zeroSquareCoords=0,fullSquareCoords=0;
for(let f=0;f<84;f++){
 const n=1+rnd(6),d=1+rnd(5),D=1n<<BigInt(2+rnd(160));
 let prev=n;
 const c=Array.from({length:d},(_,l)=>{
   const m=l===d-1?1:1+rnd(4),scale=f%3===0?1n<<BigInt(30+rnd(80)):1n;
   const row=Array.from({length:m},()=>({a:Array.from({length:prev},()=>BigInt(rnd(15)-7)*scale+BigInt(rnd(3)-1)),b:BigInt(rnd(19)-9)*scale}));
   prev=m;return row;
 });
 const A=compile(c,n,D);fixtures++;
 // Check the entire matrix square independently using literal dot products.
 for(let i=0;i<A.N;i++)for(let j=0;j<A.N;j++){
   let z=0n,mm=0n;
   for(let k=0;k<A.N;k++){z+=A.R[i][k]*A.R[k][j];if(f<8)mm+=A.M[i][k]*A.M[k][j];}
   assert.equal(z,0n);zeroSquareCoords++;
   if(f<8){assert.equal(mm,BigInt(A.N)*A.K*A.K);fullSquareCoords++;}
 }
 let total=0,base=0;
 for(let k=0;k<=n;k++){
   slices++;
   let got=0,above=0;
   for(let mask=0;mask<1<<n;mask++){
     const x=vec(n,mask),dir=Math.sign(pop(x)-k);
     const pad=Array.from({length:4*n},(_,j)=>+(j<3*n-k));
     let v=[...x.flatMap(g=>[g,0,1,0]),...pad,...Array.from({length:A.w-2*n},()=>rail(1)).flat()];
     assert.equal(v.length,A.N);
     assert.equal(pop(v)-A.N/2,pop(x)-k);
     let o=x.slice();
     for(let l=0;l<d;l++){
       o=c[l].map(g=>ev(g,o));
       // Evaluate only the literal, tied positive integer matrix.
       v=A.M.map(row=>{const s=dot(row,v);gateChecks++;assert.notEqual(s,A.th);return +(s>=A.th);});
       steps++;
       if(dir!==0)assert(v.every(z=>z===(dir>0?1:0)));
       else {
         assert.equal(pop(v),A.N/2);
         for(let i=0;i<A.w;i++)assert.deepEqual(v.slice(4*i,4*i+4),rail(v[4*i]));
         assert.deepEqual(v.slice(4*A.constId,4*A.constId+4),rail(1));
         assert.deepEqual(o.map((_,j)=>v[4*(A.starts[l]+j)]),o);
       }
     }
     const y= v[A.out];
     assert.equal(y,dir===0?o[0]:+(dir>0));
     got+=y;above+=+(dir>0);assignments++;
     if(k===0)base+=o[0];
   }
   total+=got-above;
 }
 assert.equal(total,base);
}
console.log(JSON.stringify({fixtures,slices,assignments,steps,gateChecks,zeroSquareCoords,fullSquareCoords}));
