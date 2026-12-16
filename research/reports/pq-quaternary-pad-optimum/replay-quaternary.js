"use strict";
// Exact synthetic arithmetic for tiny finite groups only.
const polynomials=[0,3,7,11,19,37,67];
let chars=0,diff=0,groups=0,quotients=0;
for(let m=1;m<=6;m++){
 const N=1<<m,P=polynomials[m],mask=N-1;
 function mul(a,b){
  let c=0;for(;b;b>>=1){if(b&1)c^=a;a<<=1;if(a&N)a^=P;}
  return c;
 }
 for(let a=1;a<N;a++)if(new Set(Array.from({length:N},(_,b)=>mul(a,b))).size!==N)throw Error("not a field");
 const root=Array(N);
 for(let x=0;x<N;x++)root[mul(x,x)]=x;
 if(root.some(x=>x===undefined)||new Set(root).size!==N)throw Error("square root");
 const add=(a,b)=>((a^b)&mask) | (((a^b)>>m ^ root[mul(a&mask,b&mask)])<<m);
 const neg=a=>(a^(a&mask)<<m);
 const D=Array(N*N).fill(0);
 for(let a=0;a<N;a++)for(let b=0;b<N;b++){
  const t=add(a,neg(b));D[t]++;diff++;
 }
 for(let i=0;i<N*N;i++){
   let z=i===0?N:i&mask?1:0;
   if(D[i]!==z)throw Error("difference histogram");
 }
 const coord=Array(N*N).fill(-1);
 for(let u=0;u<N*N;u++){
  let g=0;
  for(let i=0;i<m;i++)for(let j=0;j<(u>>(2*i)&3);j++)g=add(g,1<<i);
  if(coord[g]!==-1)throw Error("invalid quaternary basis");
  coord[g]=u;
 }
 for(let u=0;u<=m;u++)for(let v=0;u+v<=m;v++){
  if(u+v===0)continue;
  const dimension=2*u+v,Q=1<<dimension,O=1<<(2*u);
  for(let a=0;a<Q;a++){
   let re=0,im=0;
   for(let x=0;x<N;x++){
    const t=coord[x];let s=0;
    for(let j=0;j<u;j++)s+=(a>>(2*j)&3)*(t>>(2*j)&3);
    for(let j=0;j<v;j++)s+=2*(a>>(2*u+j)&1)*(t>>(2*(u+j))&1);
    switch(s&3){case 0:re++;break;case 1:im++;break;case 2:re--;break;case 3:im--;break;}
   }
   const odd=Array.from({length:u},(_,j)=>a>>(2*j)&1).some(x=>x!==0);
   if(re*re+im*im!==(a===0?N*N:odd?N:0))throw Error("Fourier spectrum");
   chars++;
  }
  quotients++;
 }
 groups++;
}
const K=100n*15n*8759n*2n**256n;
if(!(2n**278n<K&&K<2n**280n&&2n**512n-1n<=K*(2n**233n-1n)))throw Error("bit threshold");
console.log(JSON.stringify({groups,orderedDifferences:diff,quotients,characters:chars}));
