"use strict";
const choose=(n,k)=>{
 if(n<0||k<0||k>n)return 0n;
 let z=1n;
 for(let i=1;i<=Math.min(k,n-k);i++)z=z*BigInt(n-i+1)/BigInt(i);
 return z;
};
const coeff=[];
let A=[1n];coeff.push(A);
for(let k=1;k<=52;k++){
 const B=Array.from({length:A.length+2},()=>0n);
 for(let i=0;i<A.length;i++)for(let j=0;j<3;j++)B[i+j]+=A[i];
 coeff.push(B);A=B;
}
function gaps(l,k){
 const x=coeff[k][l-k]??0n;
 let y=0n;for(let j=0;3*j<=l-k;j++)y+=(j%2?-1n:1n)*choose(k,j)*choose(l-1-3*j,k-1);
 if(x!==y)throw Error('coefficient disagreement');
 return x;
}
const dom=(l,k,c)=>{
 const z=gaps(l,k);
 if(!c)return z;
 const v=BigInt(l)*z,d=BigInt(k);
 if(v%d)throw Error('noninteger cycle count');
 return v/d;
};
const signs=[
 [5n**4n,3n**6n],[7n**6n,2n*4n**8n],
 [(2n*4n**8n)**5n*(5n**4n)**7n,(7n**6n)**5n*(3n**6n)**7n]
];
if(signs.some(([a,b])=>a>=b)||dom(7,3,true)!==14n)throw Error('endpoint inequality');
let checked=0;
const exact=[];
for(const [cyclic,ls] of [[true,[3,5,6,...Array.from({length:56},(_,i)=>8+i)]],[false,Array.from({length:64},(_,i)=>64+i)]]){
 for(const l of ls){
  const k=Math.floor(2*l/5),r=2*l%5;
  const a=dom(l,k,cyclic),b=dom(l,k+ +(r>0),cyclic),t=choose(5,r)*a**BigInt(5-r)*b**BigInt(r);
  const lower=5n**BigInt(l);
  if(!(a>0n&&b>0n&&t>=lower))throw Error('group coefficient bound');
  if(t===lower)exact.push([cyclic,l]);checked++;
 }
}
if(JSON.stringify(exact)!=='[[true,5],[true,10],[true,15]]')throw Error('equality cases');
const fixtures=[[0,7,2,5,9,3,11,6,1,10,4,8],[0,8,2,13,10,15,5,11,7,3,12,9,1,6,14,4],[0,11,12,7,3,16,1,9,6,19,10,2,8,15,5,18,13,4,17,14]];
const counts=[];
for(const P of fixtures){
 const n=P.length,mod=(i,j)=>((i%j)+j)%j;
 if(P.slice().sort((x,y)=>x-y).some((x,i)=>x!==i))throw Error('not a cyclic order');
 const red=P.map((u,j)=>[u,P[(j+1)%n]]);
 const blue=Array.from({length:n},(_,i)=>[i,(i&~3)+mod(i+1,4)]);
 const R=Array(n).fill(0),B=Array(n).fill(0);
 for(const [x,y] of red){R[x]|=1<<y;R[y]|=1<<x;}
 for(const [x,y] of blue){B[x]|=1<<y;B[y]|=1<<x;}
 for(let i=0;i<n;i++){
  if(R[i]&B[i])throw Error('not simple');
  for(let j=i+1;j<n;j++)if(((R[i]|B[i])>>j&1) && ((R[i]|B[i])&(R[j]|B[j])))throw Error('triangle');
 }
 if(P.filter((v,i)=>v<4&&i%2===0).length!==3)throw Error('parity requirement');
 let candidates=0;
 for(let s=0;s<1<<n;s++){
  let ok=true;
  for(let i=0;i<n;i++)if((s>>i&1) && (s&R[i])){ok=false;break;}
  if(!ok)continue;candidates++;
  if(B.every((a,i)=>s&(a|1<<i)))throw Error('unexpected closed dominator');
 }
 counts.push({n,subsets:1<<n,redIndependent:candidates});
}
console.log(JSON.stringify({checked,exact,counts}));
