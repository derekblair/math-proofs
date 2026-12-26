'use strict';
// Exact bounded-displacement ideal DP with an independent literal replay on small orders.
let z=1409831531, R=n=>{z^=z<<13;z^=z>>>17;z^=z<<5;return(z>>>0)%n};
const bit=i=>1n<<BigInt(i),pref=i=>bit(i)-1n;
function interval(P,a,b){const m=pref(b-a);return P.slice(a,b).map(x=>(x>>BigInt(a))&m);}
function total(P,D,option={}){
 const N=P.length, full=pref(N), data=option.add?P.map((p,i)=>i===option.add[1]?p|bit(option.add[0]):p):P;
 const k=option.k??0, start=option.start??0n;let A=new Map([[start,1n]]);
 for(let i=k;i<N;i++){
  const next=new Map();
  for(const [s,c] of A)for(let j=Math.max(0,i-D);j<Math.min(N,i+D+1);j++){
   const v=bit(j);if(s&v||data[j]&~s)continue;
   const t=s|v;
   if((t&pref(Math.max(0,i+1-D)))!==pref(Math.max(0,i+1-D)))continue;
   if(option.force===i+1&&t!==pref(i+1))continue;
   next.set(t,(next.get(t)||0n)+c);
  } A=next;
 }
 return A.get(full)||0n;
}
function exactLiteral(P,a,b){
 let m=0n,k=0n,N=P.length;
 const walk=(s,h=undefined)=>{if(s===pref(N)){m++;if(h===a)k++;return;}
  for(let i=0;i<N;i++)if(!(s&bit(i))&&!(P[i]&~s))walk(s|bit(i),h??((i===a||i===b)?i:undefined));
 };
 walk(0n);return [m,k];
}
const choose=(n,k)=>{let c=1n;for(let j=1;j<=k;j++)c=c*BigInt(n-j+1)/BigInt(j);return c;};
function sample(N,band){
 const P=Array(N).fill(0n);
 for(let i=1;i<N;i++){P[i]=pref(Math.max(0,i-band));
  for(let t=Math.max(0,i-band);t<i;t++)if(R(5)===0)P[i]|=bit(t);
  for(let j=i-1;j>=Math.max(0,i-band);j--)if(P[i]&bit(j))P[i]|=P[j];
 }return P;
}
function degree(P){const d=Array(P.length).fill(0);
for(let j=0;j<P.length;j++)for(let i=0;i<j;i++)if(!(P[j]&bit(i))){d[i]++;d[j]++;}
return Math.max(...d);}
function ideals(P,k){
 let v=new Set([0n]);for(let i=0;i<k;i++){let w=new Set();for(const x of v)for(let j=0;j<P.length;j++)if(!(x&bit(j))&&!(P[j]&~x))w.add(x|bit(j));v=w;}
 return v;
}
let literals=0, windows=0, informative=0, prefixes=0, exact=0;
for(let i=0;i<450;i++){
 const n=3+R(6),P=sample(n,1+R(4)),D=degree(P);if(!D)continue;
 let a=0,b=0;for(let y=1;y<n;y++)for(let x=0;x<y;x++)if(!(P[y]&bit(x)))if(!b||R(3)===0){a=x;b=y;}
 const [e,q]=exactLiteral(P,a,b);
 if(e!==total(P,D)||q!==total(P,D,{add:[a,b]}))throw Error('literal small');
 literals++;
 const t=R(n-D+1);
 for(const S of ideals(P,t)){
  const a=total(P,D,{start:S,k:t}), b=total(P,D,{start:S,k:t,force:t+D}),c=choose(2*D,D);
  if(!a||b*c<a)throw Error(JSON.stringify({t,D,n}));
  prefixes++;
 }
}
for(let i=0;i<160;i++){
 const n= i<90?80+R(420):19+R(40),P=sample(n,i<90?1:2+R(2)),D=degree(P), c=choose(2*D,D);if(!D)continue;
 const e=total(P,D);
 for(let q=0;q<6;q++){
  const x=R(n-1), y=x+1+R(Math.min(2*D-1,n-x-1));
  if(P[y]&bit(x))continue;
  const L=D*(2+R(Math.max(1,Math.floor(n/(3*D)))));
  const a=Math.max(0,x-L),b=Math.min(n,y+L+1),P0=interval(P,a,b),D0=degree(P0);
  const e0=total(P0,D0),h=total(P,D,{add:[x,y]}),h0=total(P0,D0,{add:[x-a,y-a]});
  const l=Math.max(0,Math.floor(L/D)-1), pow=c**BigInt(l),p1=(c-1n)**BigInt(l);
  const sides=Number(a>0)+Number(b<n), err=BigInt(sides)*p1, diff=h*e0-h0*e;
  if(!diff)exact++;
  if(err<pow)informative++;
  if((diff<0n?-diff:diff)*pow>err*e*e0)throw Error('TV bound');
  windows++;
 }
}
console.log({literals,prefixes,windows,informative,exact});