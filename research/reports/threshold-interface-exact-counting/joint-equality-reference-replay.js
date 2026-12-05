'use strict';
// Exact weighted equality representation check for joint (not side-local) references.
let labels=0,valid=0,corrupt=0,nonlocal=0,mobius=0;
const ok=(x,s)=>{if(!x)throw Error(s);};
const eq=(a,b,c,d)=>({a,b,c,d}), all=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const value=(z,x,y)=>z.a[x]===z.b[y]?z.c[x]*z.d[y]:0;
const singleton=(x0,y0,P,Q,w)=>eq(all(P,x=>x===x0?0:1),all(Q,y=>y===y0?0:2),all(P,()=>w),all(Q,()=>1));
function andGate(i,j,P,Q){
 return eq(all(P,x=>(x>>i&1)?1:0),all(Q,y=>(y>>j&1)?1:2),all(P,()=>1),all(Q,()=>1));
}
const op=(u,v)=>eq(u.a.map((k,i)=>k+':'+v.a[i]),u.b.map((k,i)=>k+':'+v.b[i]),u.c.map((x,i)=>x*v.c[i]),u.d.map((x,i)=>x*v.d[i]));
function sum(z){const d=new Map();for(let y=0;y<z.b.length;y++)d.set(z.b[y],(d.get(z.b[y])??0n)+BigInt(z.d[y]));
 return z.a.reduce((t,a,x)=>t+BigInt(z.c[x])*(d.get(a)??0n),0n);
}
function squares(ss){return ss.reduce((s,u)=>s+ss.reduce((v,w)=>v+sum(op(u,w)),0n),0n);}
for(let j=0;j<28;j++){
 const a=2+j%3,b=2+(j>>1)%3,P=1<<a,Q=1<<b;
 const dict=[];
 for(let i=0;i<a;i++)for(let k=0;k<b;k++)dict.push(andGate(i,k,P,Q));
 ok(dict[0].a[0]!==dict[0].a[1]&&dict[0].b[0]!==dict[0].b[1],'nonlocal gate');
 ++nonlocal;
 const raw=[];
 for(let i=0;i<dict.length;i++){
  const g=dict[i], w=((i+j+1)%7)-4;
  raw.push({...g,c:g.c.map(c=>c*w)},{...g,c:g.c.map(c=>-c*w)});
 }
 raw.push(eq(all(P,()=>0),all(Q,()=>0),all(P,x=>x-2),all(Q,()=>1)));
 raw.push(eq(all(P,()=>0),all(Q,()=>0),all(P,()=>1),all(Q,y=>3*y-5)));
 function test(L){
  const E=(x,y)=>L.reduce((v,g)=>v+value(g,x,y),0);
  const A=all(P,x=>E(x,0)),B=all(Q,y=>E(0,y)-E(0,0));
  const Z=L.concat([eq(all(P,()=>0),all(Q,()=>0),A.map(z=>-z),all(Q,()=>1)),eq(all(P,()=>0),all(Q,()=>0),all(P,()=>1),B.map(z=>-z))]);
  const s=squares(Z);
  let literal=0n;for(let x=0;x<P;x++)for(let y=0;y<Q;y++){literal+=BigInt((E(x,y)-A[x]-B[y])**2);++labels;}
  ok(s===literal,'weighted equality closure exact');return s;
 }
 ok(test(raw)===0n,'joint cancellations additive');++valid;
 ok(test(raw.concat([singleton(1,1,P,Q,1)]))===1n,'catch one joint defect');++corrupt;
 // Joint-reference signed interpolation on an arbitrary active subset.
 for(let x=0;x<P;x++)for(let y=0;y<Q;y++){
  const k=3,inds=[0,1,2], b=inds.map(i=>value(dict[i],x,y));
  const ws=[2,-3,4].map((w,i)=>w*(1-2*b[i])),h=inds.filter(i=>((x+y+j)>>(i%2)&1)===1);
  const target=x+3*y-6;
  let total=0;
  for(let mask=0;mask<1<<h.length;mask++){
   let a=0;for(let v=mask;;v=(v-1)&mask){
    let g=target,sg=1;for(let i=0;i<h.length;i++){if(v>>i&1)g+=ws[h[i]];else if(mask>>i&1)sg=-sg;}
    a+=sg*+(g===0);if(!v)break;
   }total+=a;
  }
  ok(total===+(h.reduce((z,i)=>z+ws[i],target)===0),'joint sign Möbius');++mobius;
 }
}
console.log({labels,valid,corrupt,nonlocal,mobius});
