
"use strict";
const F=2n**48n;
function fl(x,y){if(y<=0n)throw Error("den");const q=x/y;return x<0n && x%y!==0n?q-1n:q}
function ce(x,y){return -fl(-x,y)}
const rat=(a,b=1)=>{a=BigInt(a);b=BigInt(b);return [fl(a*F,b),ce(a*F,b)]};
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const neg=a=>[-a[1],-a[0]];
const sub=(a,b)=>add(a,neg(b));
const mn=a=>a.reduce((s,t)=>s<t?s:t);
const mx=a=>a.reduce((s,t)=>s>t?s:t);
const mul=(a,b)=>{const t=a.flatMap(x=>b.map(y=>x*y));return [fl(mn(t),F),ce(mx(t),F)]};
const sq=a=>{if(a[0]<=0n&&a[1]>=0n)return [0n,ce(mx(a.map(x=>x*x)),F)];const t=a.map(x=>x*x);return [fl(mn(t),F),ce(mx(t),F)]};
const div=(a,b)=>{if(b[0]<=0n)throw Error("denominator inconclusive");
  const p=a.flatMap(x=>b.map(y=>fl(x*F,y))),q=a.flatMap(x=>b.map(y=>ce(x*F,y)));
  return [mn(p),mx(q)];};
const z=rat(0),one=rat(1),two=rat(2),three=rat(3);
const sum=ar=>ar.reduce((a,b)=>add(a,b),z);
function ln_at(x,d) {
 const t=fl((x-d)*F,x+d),r=fl(t*t,F);
 let pow=t,a=0n;
 for(let i=0n;i<16n;i++){a+=fl(pow,2n*i+1n);pow=fl(pow*r,F);}
 return [2n*a,2n*a+200n];
}
const ln2=ln_at(2n,1n);
function logpoint(v){
 if(v<=0n)throw Error("cannot enclose log");
 let x=v,d=F,k=0n;
 while(x<d){x*=2n;k--;}
 while(x>=2n*d){d*=2n;k++;}
 const a=ln_at(x,d);
 return k>=0n?[a[0]+k*ln2[0],a[1]+k*ln2[1]]:[a[0]+k*ln2[1],a[1]+k*ln2[0]];
}
const ln=a=>[logpoint(a[0])[0],logpoint(a[1])[1]];
const jet=(a,b=z,c=z)=>[a,b,c];
const jsub=(a,b)=>a.map((x,i)=>sub(x,b[i]));
const jneg=a=>a.map(neg);
function jmul(a,b){return [
 mul(a[0],b[0]), add(mul(a[1],b[0]),mul(a[0],b[1])),
 sum([mul(a[2],b[0]),mul(two,mul(a[1],b[1])),mul(a[0],b[2])])
];}
const jprod=(...x)=>x.reduce(jmul);
function hyperT(t,q) {
 const b=jet(q,one),a=jsub(jet(one),b);
 const T=jet(t),T2=jet(mul(two,t)),D=mul(sub(one,t),sub(one,mul(two,t)));
 const C=[
  jprod(a,jsub(a,T),jsub(a,T2)),
  jprod(jet(three),b,a,jsub(a,T)),
  jprod(jet(three),a,b,jsub(b,T)),
  jprod(b,jsub(b,T),jsub(b,T2))
 ].map(j=>j.map(x=>div(x,D)));
 const [S,S1,S2]=jprod(jet(three),b,a).map(x=>div(x,sub(one,t)));
 const logs=C.map(x=>ln(x[0]));
 const H=neg(sum(C.map((p,i)=>mul(p[0],logs[i]))));
 const H1=neg(sum(C.map((p,i)=>mul(p[1],logs[i]))));
 const H2=neg(sum(C.map((p,i)=>add(mul(p[2],logs[i]),div(sq(p[1]),p[0])))));
 return [sub(mul(H1,S),mul(H,S1)),
      sum([mul(H2,sq(S)),neg(mul(H,mul(S2,S))),
        neg(mul(two,mul(H1,mul(S,S1)))),mul(two,mul(H,sq(S1)))])];
}
function verify(lo,hi,ord){
 const t=[0n,rat(1,36)[1]], todo=[[t,[lo,hi],0]];
 let pass=0,peak=0,boxes=0,minimum=null;
 while(todo.length){
  const [t,q,d]=todo.pop();boxes++;peak=Math.max(peak,d);
  if(d>24||boxes>100000)throw Error("not fully covered");
  let a=hyperT(t,q)[ord-1];
  const margin=ord===1?-a[1]:a[0];
  if(margin>0n){pass++;if(minimum===null||margin<minimum)minimum=margin;continue;}
  const split=(d%3!==1)?q:t;
  const m=(split[0]+split[1])/2n;
  for(const next of [[split[0],m],[m,split[1]]]) {
   if(d%3!==1)todo.push([t,next,d+1]);else todo.push([next,q,d+1]);
  }
 }
 return {ord,pass,peak,boxes,min:minimum.toString()};
}
if(7n**21n <= 2n**22n*5n**15n)throw Error("small-duty count entropy");
const a=verify(rat(1,10)[0],rat(9,20)[1],1);
const b=verify(rat(9,20)[0],rat(1,2)[1],2);
console.log(JSON.stringify({a,b}));

if(a.pass!==212||a.peak!==10||a.boxes!==423||a.min!=="356846160554"||b.pass!==32||b.peak!==5||b.boxes!==63||b.min!=="61477010784461")throw Error("replay mismatch");
