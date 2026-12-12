/* Exact canonical single central Hamming-slice encoding replay. */
const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
const cubePath=(r,u,v,l)=>{
 const D=u^v,d=pop(D);if(l===d){const P=[u];let i=u;for(let z=D;z;z&=z-1){i^=z&-z;P.push(i)}return P;}
 const bit=D&-D,rem=(1<<r)-1-bit;
 const down=x=>{const q=bit-1;return (x&q)|((x>>1)&~q)};
 const up=(x,b)=>{const q=bit-1;return (x&q)|((x&~q)<<1)|b};
 const U=down(u),V=down(v),C=U^V;
 const w=d>=3?U^(C&-C):U^((rem?(d===1?((1<<(r-1))-1):((1<<(r-1))-1)^C):0)&-(d===1?((1<<(r-1))-1):((1<<(r-1))-1)^C));
 const a=pop(U^w),b=pop(V^w),A=(1<<(r-1))-(a%2?1:2),B=(1<<(r-1))-(b%2?1:2);
 if(a<1||b<1)throw Error("bridge "+[r,u,v,l,d,w,a,b]);
 let j=Math.min(A,l-1-b);if(j<a||l-1-j>B||j%2!==a%2)throw Error("path split");
 return [...cubePath(r-1,U,w,j).map(x=>up(x,u&bit)),...cubePath(r-1,w,V,l-1-j).map(x=>up(x,v&bit))];
};
function scheme(n){
 const r=Math.ceil(Math.log2(n+1)),w=(r-1)%2===n%2?r-1:r-2;
 const a=1,c=((1<<w)-1)<<1,b=c&-c,dummy=r-w-1,N=n+r+1+dummy;
 const path=cubePath(r,a,a^c,n);
 if(path.length!==n+1||new Set(path).size!==n+1||path[0]!==a||path[n]!== (a^c)||path.some((x,i)=>i&&pop(x^path[i-1])!==1))throw Error("not path");
 const D=dummy?1<<(r+1):0;
 return {N,r,tags:path.map(x=>[x|D,(x^a^b)|(1<<r)|D])};
}
const B=(i)=>(1<<i)-1;
let pathCalls=0,inputs=0,branchChecks=0,linearTests=0,gateChecks=0;
for(let r=1;r<=5;r++){const N=1<<r;for(let u=0;u<N;u++)for(let v=0;v<N;v++)if(u!==v){const d=pop(u^v);for(let l=d;l<N;l+=2){
 const P=cubePath(r,u,v,l);
 if(P.length!==l+1||new Set(P).size!==P.length||P[0]!==u||P[l]!==v||P.some((x,i)=>i&&pop(x^P[i-1])!==1))throw Error("bad general path");
 pathCalls++;
}}}
for(let n=4;n<=13;n++){
 const {N,r,tags}=scheme(n);if(N>n+r+2||N%2)throw Error("overhead");
 const T=N/2,seen=new Set();
 for(let x=0;x<1<<n;x++){
  let hit=-1,track=-1;
  for(let t=0;t<2;t++)for(let i=0;i<=n;i++){
   const y=x^B(i),tag=tags[i][t];
   if(pop(y)+pop(tag)!==T)continue;
   let ok=true;
   for(let j=0;j<i;j++){
    const k=i-j,H=k-2*pop(y&(B(i)^B(j)))+pop(tags[j][t])-pop(tag);
    if(H!==pop(x^B(j))+pop(tags[j][t])-T)throw Error("linear test");
    linearTests++;if(!H)ok=false;
   }
   if(ok){if(hit!==-1)throw Error("multiple canonical encodings");hit=i;track=t;}
  }if(hit===-1)throw Error("no encoding");
  const y=x^B(hit),tag=tags[hit][track], key=y|(tag<<n);
  if(seen.has(key))throw Error("collision");seen.add(key);inputs++;
 }
 const gates=[{w:Array.from({length:n},(_,i)=>(i%5)-2),b:1},{w:Array.from({length:n},(_,i)=>(i%7)-3),b:0}];
 for(let k=0;k<=n;k++)for(let t=0;t<2;t++)for(let y=0;y<1<<n;y+=7){
  const tag=tags[k][t];
  if(pop(y)+pop(tag)!==T)continue;
  for(let j=0;j<=n;j++)for(let u=0;u<2;u++)for(const {w,b}of gates){
   const s=w.reduce((s,v,i)=>s+(y>>i&1?(i<j?-v:v):0)+(i<j?v:0),-b);
   const expected=tags[j][u]===tag&&w.reduce((s,v,i)=>s+(((y^B(j))>>i&1)?v:0),0)>=b;
   if((s-1000*pop(tag^tags[j][u])>=0)!==expected)throw Error("gated transform");
   gateChecks++;
  }branchChecks++;
 }
}
console.log(JSON.stringify({pathCalls,inputs,branchChecks,linearTests,gateChecks}));