
const abs=x=>x<0n?-x:x, gcd=(x,y)=>y===0n?abs(x):gcd(y,x%y);
function f(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const d=gcd(a,b);return[a/d,b/d];}
const ad=(u,v)=>f(u[0]*v[1]+v[0]*u[1],u[1]*v[1]), sb=(u,v)=>ad(u,[-v[0],v[1]]), ml=(u,v)=>f(u[0]*v[0],u[1]*v[1]), dv=(u,v)=>f(u[0]*v[1],u[1]*v[0]);
const add=(x,y)=>x.map((v,i)=>ad(v,y[i])),sub=(x,y)=>x.map((v,i)=>sb(v,y[i])),mul=(a,x)=>x.map(v=>ml(a,v));
const z=n=>Array.from({length:n},()=>f(0)),ok=(v,s)=>{if(!v)throw Error(s);};
let seed=74067;function r(a){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%a;}
function go(P,Q,R,lo,hi,ridge=0,rounded=false){
 const N=P+Q,B=z(N);
 for(let i=0;i<P;i++)for(let j=0;j<Q;j++){B[i]=ad(B[i],f(R[i][j]));B[P+j]=sb(B[P+j],f(R[i][j]));}
 function L(x){let t=z(N);for(let i=0;i<P;i++)for(let j=0;j<Q;j++){
   let w=ml(f(R[i][j]**2+ridge),sb(x[i],x[P+j]));t[i]=ad(t[i],w);t[P+j]=sb(t[P+j],w);
 }return t;}
 function inv(h){let s=h.slice(0,P).reduce(ad,f(0));return h.map((t,i)=>i<P?dv(t,f(Q)):dv(ad(t,dv(s,f(Q))),f(P)));}
 const g=inv(B),A=x=>inv(L(x));
 let q=z(N),steps=0;
 if(lo===hi){q=mul(f(1,hi*hi+ridge),g);steps=1;}
 else{
  const alpha=lo*lo+ridge,beta=hi*hi+ridge,gamma=f(2,beta-alpha),c=f(beta+alpha,beta-alpha);
  let d0=f(1),d1=c,q0=z(N),q1=mul(gamma,g);
  const M=x=>sub(mul(c,x),mul(gamma,A(x))), T=Math.ceil(Math.sqrt(beta/alpha)*(Math.ceil(Math.log2(P*Q))+4));
  if(rounded){
    const scale=1n<<40n, rnd=x=>f(x[0]*scale/x[1],scale);
    const gauge=x=>{let y=x.map(rnd);let mean=dv(y.slice(P).reduce(ad,f(0)),f(Q));return y.map(v=>sb(v,mean));};
    let h0=z(N),s0=rnd(c),h1=gauge(mul(dv(gamma,s0),g));
    for(let i=1;i<T;i++){
      let s1=rnd(sb(ml(f(2),c),dv(f(1),s0)));if(s1[0]<s1[1])s1=f(1);
      let h2=gauge(add(sub(mul(dv(f(2),s1),M(h1)),mul(dv(f(1),ml(s0,s1)),h0)),mul(dv(ml(f(2),gamma),s1),g)));
      h0=h1;h1=h2;s0=s1;
    }
    q=h1;steps=T;
  }else{
  for(let i=1;i<T;i++){
   let d2=sb(ml(f(2),ml(c,d1)),d0),q2=add(sub(mul(f(2),M(q1)),q0),mul(ml(f(2),ml(gamma,d1)),g));
   d0=d1;d1=d2;q0=q1;q1=q2;
  }
  q=mul(dv(f(1),d1),q1);steps=T;
  }
 }
 let A0=Array.from({length:N-1},(_,i)=>{let e=z(N);e[i]=f(1);return L(e).slice(0,N-1);});
 for(let i=0;i<N-1;i++)A0[i].push(B[i]);
 for(let c=0;c<N-1;c++){
   let pivot=A0[c][c];ok(pivot[0]!==0n,"grounded SPD");
   A0[c]=A0[c].map(v=>dv(v,pivot));
   for(let j=0;j<N-1;j++)if(j!==c){let t=A0[j][c];A0[j]=A0[j].map((v,k)=>sb(v,ml(t,A0[c][k])));}
 }
 let exact=A0.map(a=>a[N-1]).concat([f(0)]),d=sub(q,exact),Ld=L(d),loss=d.map((x,i)=>ml(x,Ld[i])).reduce(ad,f(0));
 ok(loss[0]>=0n&&loss[0]<loss[1],"exact excess <1");
 return steps;
}
let cases=0,iterations=0;
for(let i=0;i<40;i++){let a=2+r(4),b=2+r(4),lo=1+r(2),up=lo+r(5),
 R=Array.from({length:a},()=>Array.from({length:b},()=>(r(2)?-1:1)*(lo+r(up-lo+1))));
 iterations+=go(a,b,R,lo,up);cases++;}
let roundedCases=0,roundedIterations=0;
for(let i=0;i<40;i++){
 let a=2+r(4),b=2+r(4),hi=1+r(12),rho=1+r(4);
 const R=Array.from({length:a},()=>Array.from({length:b},()=>r(2*hi+1)-hi));R[0][0]=0;
 roundedIterations+=go(a,b,R,0,hi,rho,true);++roundedCases;
}
console.log({cases,iterations,roundedCases,roundedIterations});
