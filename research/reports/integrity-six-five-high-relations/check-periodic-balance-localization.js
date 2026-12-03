// Exact check of endpoint localization for a movable query in a 2x2 period.
const assert=require("node:assert/strict");
const MM=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const sub=(a,b,k,l)=>a.map((x,i)=>k*x-l*b[i]);
const eye=[1n,0n,0n,1n];
const rawsgn=x=>x>0n?1:x<0n?-1:0;
const add=([a,b],[c,d])=>[a+c,b+d];
const neg=([a,b])=>[-a,-b];
const scale=([a,b],c)=>[a*c,b*c];
function kernel(T,Q,ratios=[1n,3n,2n,3n]) {
  const [a,b,c,d]=T;
  const D=(a-d)**2n+4n*b*c;
  const plus=[a+d,1n], minus=[a+d,-1n];
  const times=([a,b],[c,d])=>[a*c+D*b*d,a*d+b*c];
  function sign([a,b]) {
    if(!a||!b||rawsgn(a)===rawsgn(b))return rawsgn(a||b);
    return rawsgn(a)*rawsgn(a*a-D*b*b);
  }
  const abs=z=>sign(z)<0?neg(z):z;
  const R=[[[2n*b,0n],[d-a,1n]],[[2n*b,0n],[d-a,-1n]]];
  const L=[[[a-d,1n],[2n*b,0n]],[[d-a,1n],[-2n*b,0n]]];
  function coefficient(F,i,j) {
    return F.reduce((u,f,k)=>add(u,scale(times(L[i][k>>1],R[j][k%2]),f)),[0n,0n]);
  }
  const [loNum,loDen,hiNum,hiDen]=ratios;
  const forms=[sub(Q,T,loDen,loNum),sub(T,Q,hiNum,hiDen)].map(F=>
    [coefficient(F,0,0),coefficient(F,1,0),coefficient(F,0,1),coefficient(F,1,1)]);
  let denom=1n;
  function smallEnough() {
    return forms.every(([a,b,c,d])=>{
      if(sign(a))return sign(add(scale(abs(a),denom**2n),
        neg(add(scale(add(abs(b),abs(c)),denom),abs(d)))))>0;
      return [b,c].every(z=>!sign(z)||sign(add(scale(abs(z),denom),neg(abs(d))))>0);
    });
  }
  while(!smallEnough())denom*=2n;
  const eigPairs=[...R[1].map((x,i)=>[abs(x),R[0][i]]),...L[1].map((x,i)=>[abs(x),L[0][i]])];
  let H=0,p=[1n,0n],q=[1n,0n];
  while(!eigPairs.every(([x,y])=>sign(add(times(y,p),neg(scale(times(x,q),denom))))>0)){
    ++H;p=times(p,plus);q=times(q,abs(minus));
  }
  return {H, zero:forms.filter(f=>!sign(f[0])).length};
}
function localData(pred,x,z){
  const counts=new Map();
  const total=[0n,0n,0n,0n];
  const n=pred.length;
  function walk(mask,order){
    if(order.length<n){
      for(let i=0;i<n;i++)if(!(mask>>i&1)&&(mask&pred[i])===pred[i])
        walk(mask|1<<i,[...order,i]);
      return;
    }
    const first=order[0]===x,last=order.at(-1)===z;
    const weights=[1n,BigInt(last),BigInt(first),BigInt(first&&last)];
    weights.forEach((w,i)=>{total[i]+=w;});
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(!(pred[b]>>a&1)&&order.indexOf(a)<order.indexOf(b)){
      const key=a*n+b;
      if(!counts.has(key))counts.set(key,[0n,0n,0n,0n]);
      weights.forEach((w,i)=>{counts.get(key)[i]+=w;});
    }
  }
  walk(0,[]);
  return {total,marks:[...counts.values()]};
}
const blocks=[
  localData([0],0,0),localData([0,0],0,1),localData([0,0,0],0,0),
  localData([0,1,0],2,2),localData([0,0,3,1],1,3),
  localData([0,0,1,1,15,3],1,5),localData([0,0,1,5,3,1],1,4)
];
const cases=[];
for(let a=0;a<blocks.length;a++)for(let b=0;b<blocks.length;b++){
  const A=blocks[a],B=blocks[b],T=MM(A.total,B.total);
  for(const Q of [
    ...A.marks.map(Q=>MM(Q,B.total)),...B.marks.map(Q=>MM(A.total,Q)),
    MM(MM(A.total,[0n,0n,0n,1n]),B.total)
  ])cases.push([T,Q]);
}
const genuineCases=cases.length;
const T=[4n,2n,2n,4n];
for(let a=0n;a<=4n;a++)for(let b=0n;b<=2n;b++)
for(let c=0n;c<=2n;c++)for(let d=0n;d<=4n;d++) if(a+b+c+d===4n)
  cases.push([T,[a,b,c,d]]);
let profiles=0, full=0, removed=0, zero=0, widestH=0;
const vecs=[[0n,1n],[1n,0n],[1n,1n],[2n,7n],[11n,3n]];
for(const [T,Q] of cases){
  const {H,zero:z}=kernel(T,Q);zero+=z;widestH=Math.max(widestH,H);
  const P=[eye];
  for(let j=0;j<80;j++)P.push(MM(P.at(-1),T));
  for(const u of vecs)for(const v of vecs)for(const N of [1,3,10,17,33,64,80]){
    const bilinear=([a,b,c,d])=>u[0]*(a*v[0]+b*v[1])+u[1]*(c*v[0]+d*v[1]);
    const total=bilinear(P[N]);
    const hit=k=>{
      const q=bilinear(MM(MM(P[k],Q),P[N-k-1]));
      return total>0n && 3n*q>=total && 3n*q<=2n*total;
    };
    const keeps=k=>k<=H+1||N-1-k<=H+1;
    const answer=Array.from({length:N},(_,k)=>hit(k));
    assert.equal(answer.some(Boolean),answer.some((ok,k)=>ok&&keeps(k)));
    for(let parity=0;parity<2;parity++){
      const deep=answer.flatMap((ok,k)=>k%2===parity&&k>=H&&N-1-k>=H?[ok]:[]);
      if(deep.length)assert.equal(deep.some(Boolean),deep[0]||deep.at(-1));
    }
    ++profiles;full+=N;removed+=answer.filter((_,k)=>!keeps(k)).length;
  }
}
console.log({genuineCases,synthetic:cases.length-genuineCases,profiles,full,removed,zero,widestH});

let extra=0,equal=0;
const alternatives=[[2n,5n,3n,5n],[3n,10n,4n,5n],[0n,1n,1n,2n],[2n,3n,1n,1n]];
const all=cases.slice(0,80).concat([[[2n,2n,1n,1n],[1n,0n,0n,1n]],[[1n,2n,2n,4n],[0n,1n,1n,1n]]]);
for(const [T,Q] of all)for(const ratio of alternatives){
 const [l,d,h,e]=ratio,{H,zero}=kernel(T,Q,ratio);equal+=zero;
 const P=[eye];for(let i=0;i<35;i++)P.push(MM(P.at(-1),T));
 for(const u of vecs.slice(0,3))for(const v of vecs.slice(0,3)){
  const f=([a,b,c,d])=>u[0]*(a*v[0]+b*v[1])+u[1]*(c*v[0]+d*v[1]);
  const n=35,t=f(P[n]), full=P.slice(0,n).map((p,k)=>{const q=f(MM(MM(p,Q),P[n-1-k]));return t>0n&&d*q>=l*t&&e*q<=h*t;});
  assert.equal(full.some(Boolean),full.some((z,k)=>z&&(k<=H+1||n-1-k<=H+1)));extra++;
 }
}
console.log({extraIntervals:extra,extraZeroPerron:equal});
