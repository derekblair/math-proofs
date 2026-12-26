"use strict";
const size = z => {let n=0;for(;z;z&=z-1)++n;return n;};
const assert = (b,s) => {if (!b) throw Error(s);};
function rank(rows) {
  const B=new Map();
  for (let x of rows) while (x) {
    const p=31-Math.clz32(x);
    if (!B.has(p)) {B.set(p,x);break;}
    x^=B.get(p);
  }
  return B.size;
}
const V=[0,1,2,3,4,5,6,7], n=8, all=(1<<n)-1, combos=[];
for(let s=0;s<=all;++s)if(size(s)===4&&(s&1))combos.push(s);
const candidate=[0b00110011,0b00001111,0b00111100];
assert(candidate.every(s=>size(s)===4),"triple not balanced");
let state=2093819;
const r=d=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return (state>>>12)%d;};
let products=0,restricted=0,sumTuples=0;
for(let t=0;t<8;t++){
  const E=[];for(let i of V)for(let j of V)if(i<j&&r(2))E.push([i,j]);
  const w=z=>E.reduce((p,[i,j])=>p+(((z>>i)&(z>>j))&1),0);
  const bits=Math.ceil(Math.log2(E.length+1)), slack=1<<bits;
  const sides=candidate.flatMap(s=>[s,s^all]);
  const chosen=E.map(([i,j])=>{
    const k=sides.findIndex(s=>((s>>i)&(s>>j))&1);
    assert(k>=0,"three cuts do not cover monomial");return k;
  });
  for(let z=0;z<=all;z++)for(let u=0;u<slack;u++){
    const zlocal=[u,0,0,0,0,0];
    E.forEach(([i,j],h)=>{zlocal[chosen[h]]+=((z>>i)&(z>>j))&1;});
    const y=zlocal.reduce((a,b)=>a+b,0);
    assert(y===w(z)+u,"score tuple");++sumTuples;
  }
  for(let i=0;i<combos.length;i++)for(let j=i;j<combos.length;j++){
    const a=combos[i],b=combos[j];
    const pairs=[[a&b,(a|b)^all],[a&(b^all),b&(a^all)]].sort((p,q)=>size(q[0])-size(p[0]));
    const [A,B]=pairs[0], X=A|B;
    assert(size(A)>=n/4&&size(B)>=n/4,"large common blocks");
    let rows=V.filter(i=>A>>i&1).map(i=>E.reduce((m,[j,k])=>m|((j===i&&B>>k&1)?1<<k:(k===i&&B>>j&1)?1<<j:0),0));
    const sr=rank(rows);
    const tables=Array.from({length:4},()=>Array.from({length:1<<n},()=>[r(5),r(3)-1]));
    function product(z) {
      const [l,u]=tables[0][z&a], [g,v]=tables[1][z&(a^all)];
      const [l2,u2]=tables[2][z&b], [g2,v2]=tables[3][z&(b^all)];
      return l===g&&l2===g2 ? u*v*u2*v2 : 0;
    }
    const cell=new Map();
    for(let z=0;z<=all;z++){
      const sta=z&(X^all), m=(w(z)&1)?-1:1;
      cell.set(sta,(cell.get(sta)??0)+m*product(z));
    }
    for(const dot of cell.values()){
      assert(BigInt(dot)**2n*(1n<<BigInt(sr))<=1n<<BigInt(2*size(X)),"frozen conditional correlation");
      ++restricted;
    }
    ++products;
  }
}
console.log(JSON.stringify({graphs:8, products, restricted, sumTuples}));
