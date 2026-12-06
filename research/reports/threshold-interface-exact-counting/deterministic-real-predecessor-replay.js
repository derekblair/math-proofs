'use strict';
// Reference tuples for the deterministic scalar bracket search.
let state=92024429;function rnd(n){state=(Math.imul(1664525,state)+1013904223)>>>0;return (state>>>8)%n;}
let scoresTested=0,brackets=0,depths=0,literalTuples=0,checks=0;
function example(A,B,C){
  const d=A.length;const key=k=>A[k]+B[k];
  const lt=(p,q)=>p===-1?q!==-1:q===d?p!==d:q===-1||p===d?false:key(p)<key(q)||(key(p)===key(q)&&p<q);
  function tuples(lo,hi,l,u){
    const inside=k=>lt(lo,k)&&lt(k,hi);
    let m=0n,s=0n,t=0n;
    for(let a=l;a<u;a++)if(inside(a)){
      m++;
      for(let b=0;b<d;b++){literalTuples++;if(inside(b)&&lt(b,a)){
        s++;
        for(let c=0;c<d;c++){literalTuples++;if(inside(c)&&lt(c,a))t++;}
      }}
    }
    return [m,s,t];
  }
  let lo=-1,hi=d;
  for(;;){
    const [count]=tuples(lo,hi,0,d);
    const literal=Array.from({length:d},(_,i)=>i).filter(i=>lt(lo,i)&&lt(i,hi)).sort((i,j)=>lt(i,j)?-1:1);
    if(count!==BigInt(literal.length))throw Error('count');
    if(count===0n) break;
    const center=count-1n;
    const bound=(count*count-1n)/3n;
    function potential(l,u){const [m,s,t]=tuples(lo,hi,l,u);const p=4n*t-4n*center*s+center*center*m;
      const explicit=literal.reduce((z,k,idx)=>{if(k<l||k>=u)return z;const delta=2n*BigInt(idx)-center;return z+delta*delta;},0n);
      if(p!==explicit)throw Error('moment');
      return [m,p];
    }
    const [m0,p0]=potential(0,d);
    if(3n*p0!==count*(count*count-1n)||m0!==count)throw Error('full average');
    let l=0,u=d;
    while(u-l>1){const mid=l+Math.floor((u-l)/2);const [m,p]=potential(l,mid);
      if(m>0n&&3n*p<=m*(count*count-1n))u=mid;else l=mid;
      const [m1,p1]=potential(l,u);if(m1===0n||3n*p1>m1*(count*count-1n))throw Error('descent invariant');depths++;
    }
    const r=literal.indexOf(l);if(r<0)throw Error('not active');
    if(key(l)<=C)lo=l;else hi=l;
    const later=literal.filter(i=>lt(lo,i)&&lt(i,hi)).length;
    if(100*later>=79*literal.length)throw Error('bad contraction');
    brackets++;
  }
  const ref=A.map((x,k)=>[x+B[k],k]).filter(([x])=>x<=C).sort(([p,i],[q,j])=>p>q?-1:p<q?1:j-i)[0];
  if((ref?.[1]??-1)!==lo)throw Error('predecessor');
  checks++;scoresTested+=d;
}
for(let k=0;k<420;k++){
  const d=1+rnd(21),scale=1n<<BigInt(rnd(150)),val=()=>BigInt(rnd(8)-4)*scale+BigInt(rnd(3)-1), A=Array.from({length:d},val),B=Array.from({length:d},val);
  const p=rnd(d);
  for(const C of [A[p]+B[p],A[p]+B[p]-1n, A[p]+B[p]+1n,val()])example(A,B,C);
}
console.log(JSON.stringify({checks,scoresTested,brackets,depths,literalTuples}));