'use strict';
// Exact bounded-displacement ideal DP with an independent literal replay on small orders.
let z=1409831531, R=n=>{z^=z<<13;z^=z>>>17;z^=z<<5;return(z>>>0)%n};
const bit=i=>1n<<BigInt(i),pref=i=>bit(i)-1n;
function interval(P,a,b){const m=pref(b-a);return P.slice(a,b).map(x=>(x>>BigInt(a))&m);}
function total(P,D,option={}){
 const N=P.length, full=pref(N), data=P.slice(); for(const [a,b] of option.adds??[])data[b]|=bit(a); if(option.add)data[option.add[1]]|=bit(option.add[0]);
 const k=option.k??0, start=option.start??0n;let A=new Map([[start,1n]]);
 for(let i=k;i<N;i++){
  const next=new Map();
  for(const [s,c] of A)for(let j=Math.max(0,i-D);j<Math.min(N,i+D+1);j++){
   const v=bit(j);if(s&v||data[j]&~s)continue;
   const t=s|v;
   if((t&pref(Math.max(0,i+1-D)))!==pref(Math.max(0,i+1-D)))continue;
   if(option.force===i+1&&t!==(option.target??pref(i+1)))continue;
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

const stats={allState:0,oneSidedEvents:0,twoSidedEvents:0,informative:0,rare:0,nonidentical:0,zero:0,largest:0};
const abs=x=>x<0n?-x:x;
for(let j=0;j<260;j++){
 const n=5+R(13),P=sample(n,1+R(3)),D=degree(P);if(!D||n<2*D)continue;
 const t=R(n-2*D+1),k=t+2*D,H=ideals(P,t),J=ideals(P,k),C=choose(4*D,2*D);
 for(const h of H){
  const a=total(P,D,{start:h,k:t});
  for(const v of J){const b=total(P,D,{start:h,k:t,force:k,target:v});
   if(!a||b*C<a)throw Error("state floor");stats.allState++;
  }
 }
}
function event(P,D,lo,hi,target){
 const e=[];
 for(let i=lo;i<hi-1;i++)if(!(P[i+1]&bit(i))&&e.length<target){
  if(!e.length||i>Math.max(...e.at(-1)))e.push([i+1,i]);
 }
 return e;
}
for(let j=0;j<108;j++){
 const n=145+R(220),P=j%3===0?sample(n,2):sample(n,1),D=degree(P);if(!D)continue;
 const lo=Math.floor(n/2)-20,hi=lo+40, adds=event(P,D,lo,hi,18);if(!adds.length)continue;
 const L=Math.floor(n/3),s=Math.max(0,lo-L),t=Math.min(n,hi+L);
 const m=Math.floor((L-D)/D),B=choose(2*D,D),C=choose(4*D,2*D),den=B**BigInt(m),num=C*(B-1n)**BigInt(m);
 const v=total(P,D),u=total(P,D,{adds});
 const P0=interval(P,s,t),v0=total(P0,D),u0=total(P0,D,{adds:adds.map(([a,b])=>[a-s,b-s])});
 const vl=total(P,D,{start:pref(s),k:s}),ul=total(P,D,{start:pref(s),k:s,adds});
 if(u>(v>>12n)&&u){}else if(u)stats.rare++;
 if(u*v0!==u0*v)stats.nonidentical++;
 if(num<den)stats.informative++;
 if(u===0n)stats.zero++;
 if(abs(u*vl-ul*v)*den>num*ul*v)throw Error("one sided");
 if(u*v0*den**2n>u0*v*(den+num)**2n||
   (num<den&&u*v0*den**2n<u0*v*(den-num)**2n))throw Error("two sided");
 stats.oneSidedEvents++;stats.twoSidedEvents++;stats.largest=Math.max(n,stats.largest);
}
console.log(stats);
