"use strict";
const {lift}=require("./solver");
const codes=(n)=>Array.from({length:n},(_,i)=>i);
const subsets=(bound,n)=>{
  const out=[];
  for(let s=0;s<1<<bound;s++){
    const P=codes(bound).filter(i=>s>>i&1);
    if(P.length===n)out.push([s,P]);
  }
  return out;
};
let tests=0,globalOrders=0,ties=0,pinningFailures=0;
for(let a=0;a<=4;a++)for(let b=0;b<=4;b++){
  // One or two observations on each side may repeat or conflict; all
  // remaining local levels persist only as private bag labels.
  const A=codes(a),B=codes(b),P=A.flatMap(i=>B.map(j=>[i,j]));
  const systems=[[],...P.map(x=>[x]),...P.flatMap(x=>P.map(y=>[x,y]))];
  const LA=subsets(a+b,a),LB=subsets(a+b,b);
  for(const pins of systems){
    const obs=pins.map(([i,j])=>i), child={r:pins.map(([i,j])=>j),o:[],i:B};
    const got=new Set([...lift([A],[obs],child)].map(([X,Y])=>X[0]+";"+Y[2]));
    const literal=new Set;
    for(const [s,L] of LA)for(const [t,R] of LB){
      const u=s|t;if((u&(u+1))!==0)continue; // canonical levels fill an initial segment
      if(pins.every(([i,j])=>L[i]===R[j]))literal.add(L+";"+R);
    }
    if(got.size!==literal.size||[...got].some(k=>!literal.has(k)))throw Error(JSON.stringify({a,b,pins}));
    tests++;globalOrders+=got.size;if(!got.size)pinningFailures++;
    for(const key of got){const [L,R]=key.split(";").map(s=>s?s.split(","):[]);if(L.some(i=>R.includes(i)))ties++;}
  }
}
console.log(JSON.stringify({tests,globalOrders,ties,pinningFailures}));
