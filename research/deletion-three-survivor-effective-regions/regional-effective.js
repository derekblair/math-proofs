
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

const half=rat(1,2);
const oneThird=rat(1,3),maxT=rat(1,36)[1], topR=mul(rat(5,2),ln2), topL=mul(rat(9,2),ln2);
function e(a){
 if(a[0]<0n)throw Error("negative entropy mass");
 if(a[1]===0n)return z;
 if(a[0]===0n){const h=neg(mul([a[1],a[1]],logpoint(a[1])));return [0n,mx([h[1],rat(3,8)[1]])];}
 return neg(mul(a,ln(a)));
}
function H(p){return sum(p.map(e));}
function hbin(p){return add(e(p),e(sub(one,p)));}
function allmon(t,q){
 const l=sub(one,q), D=mul(sub(one,t),sub(one,mul(two,t)));
 function purity(x){return mul(mul(x,sub(x,t)),sub(x,mul(two,t)));}
 const p=[purity(l),mul(three,mul(mul(q,l),sub(l,t))),mul(three,mul(mul(l,q),sub(q,t))),purity(q)].map(a=>div(a,D));
 const S=div(mul(three,mul(q,l)),sub(one,t));
 return {count:p,S,Hc:H(p)};
}
function testRefs(t,npar,res){
 const qbal=sub(half,mul(rat(npar,2),t)), r=allmon(t,qbal);
 const R=div(r.Hc,r.S);
 const u=res===0?0:res===1?-1:1, q=add(oneThird,mul(rat(u,3),t)), l=sub(one,q);
 const a=mul(half,sub(l,mul(rat(+(res!==0)),t))),b=sub(l,a);
 const m=allmon(t,q),D=mul(sub(one,t),sub(one,mul(two,t)));
 const v=[
  mul(three,mul(q,mul(a,sub(a,t)))),
  mul(rat(6),mul(q,mul(a,b))),
  mul(three,mul(a,mul(q,sub(q,t)))),
  mul(three,mul(q,mul(b,sub(b,t)))),
  mul(three,mul(b,mul(q,sub(q,t))))
 ].map(x=>div(x,D));
 const p=[m.count[0],...v,m.count[3]];
 const L=div(sub(H(p),mul(R,m.S)),v[1]);
 return [R,L];
}
function certifySmall() {
 let ctr=0,maxDepth=0,pass=0;
 for(let sig=0;sig<2;sig++)for(let res=0;res<3;res++){
  const todo=[[[0n,maxT],0]];
  while(todo.length){
   const [t,d]=todo.pop();if(++ctr>10000||d>20)throw Error("reference coverage");
   const [R,L]=testRefs(t,sig,res);
   if(R[0]>=2n*ln2[1]&&R[1]<=topR[0]&&L[1]<=topL[0]){pass++;maxDepth=Math.max(maxDepth,d);continue;}
   const m=(t[0]+t[1])/2n;todo.push([[t[0],m],d+1],[[m,t[1]],d+1]);
  }
 }
 const C=mul(rat(22,25),ln2);
 const core=(t,q,entropy)=> {
  const S=div(mul(three,mul(q,sub(one,q))),sub(one,t)),D=sub(one,mul(two,t)),r=div(sub(q,t),D);
  const rr=[0,1].map(k=>{const a=allmon(t,sub(half,mul(rat(k,2),t)));return div(a.Hc,a.S)[1]});
  const rBound=[mx(rr),mx(rr)];
  return sum([div(hbin(S),S),entropy?hbin(r):z,neg(rBound),
    neg(mul(C,entropy?sub(one,r):one)),neg(mul(topL,div(q,mul(two,D))))]);
 };
 let n2=0,d2=0,pass2=0;
 const todo=[[[0n,maxT],[rat(1,20)[0],rat(1,10)[1]],0]];
 while(todo.length){
  const [t,q,d]=todo.pop();if(++n2>10000||d>20)throw Error("small duty coverage");
  const out=core(t,q,true);if(out[0]>0n){pass2++;d2=Math.max(d2,d);continue;}
  if(d%3===1){const m=(t[0]+t[1])/2n;todo.push([[t[0],m],q,d+1],[[m,t[1]],q,d+1]);}
  else{const m=(q[0]+q[1])/2n;todo.push([t,[q[0],m],d+1],[t,[m,q[1]],d+1]);}
 }
 // For q<=1/20, S<=3/20, binary ent divided by mass is decreasing; use largest costs and ignore h(r).
 const local=sub(div(hbin(rat(3,20)),rat(3,20)),
             add(topR,add(C,mul(topL,rat(9,340)))));
 if(local[0]<=0n)throw Error("tiny duty margin");
 return {ctr,maxDepth,pass,n2,d2,pass2,local:local[0].toString()};
}

function curveStrong(){
 const todo=[[[0n,maxT],[rat(1,10)[0],half[1]],0]];
 let ctr=0,dp=0,marg=null;
 while(todo.length){
  const [t,q,d]=todo.pop();if(++ctr>150000||d>21)throw Error("strong curvature not covered");
  const N=hyperT(t,q)[1],qi=sq(sub(half,q)),S=div(mul(three,mul(q,sub(one,q))),sub(one,t));
  const guard=sub(N,mul(mul(sq(S),S),add(rat(11,2),mul(rat(70),qi))));
  if(guard[0]>0n){dp=Math.max(dp,d);marg=marg===null?guard[0]:mn([marg,guard[0]]);continue;}
  if(d%3===1){const m=(t[0]+t[1])/2n;todo.push([[t[0],m],q,d+1],[[m,t[1]],q,d+1]);}
  else{const m=(q[0]+q[1])/2n;todo.push([t,[q[0],m],d+1],[t,[m,q[1]],d+1]);}
 }
 return {ctr,dp,marg:marg.toString()};
}

const v=certifySmall(),c=curveStrong();
if(JSON.stringify(v)!=='{"ctr":356,"maxDepth":6,"pass":181,"n2":349,"d2":11,"pass2":175,"local":"110523135090407"}' ||
 JSON.stringify(c)!=='{"ctr":29441,"dp":16,"marg":"1631915937"}') throw Error("replay mismatch");
console.log(JSON.stringify({v,c}));