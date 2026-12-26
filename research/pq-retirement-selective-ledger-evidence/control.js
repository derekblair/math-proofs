"use strict";
const assert=require("node:assert/strict");
const pc=x=>{let z=0;for(;x;x&=x-1)++z;return z};
const bw=(Fs, cols, i, j)=>Fs[j]>>((cols[0]>>j&1)|((cols[1]>>j&1)<<1))&1;
function actual(Fs,which,gate){
  const Q=1<<Fs.length, chosen=Array.from({length:Q},(_,i)=>i);
  const functions=new Set(chosen.map(x=>chosen.map(y=>{
    const cols=gate?[y,x]:[x,y];
    return which.every(j=>bw(Fs,cols,gate,j))?1:0;
  }).join("")));
  return functions.size;
}
function pred(Fs,which,gate){
  let n=1,z=0;
  for(const j of which){
    const A=[0,1].map(x=>[0,1].filter(y=>Fs[j]>>((gate?y:x)|((gate?x:y)<<1))&1).join(""));
    n*=new Set(A.filter(Boolean)).size;
    if(A.some(x=>x===""))z=1;
  }
  return n+z;
}
function exactVector(Fs,groups,gate){
  const Q=1<<Fs.length,N=Array.from({length:Q},(_,i)=>i);
  return new Set(N.map(x=>N.map(y=>{
    const vals=gate?[y,x]:[x,y];
    return groups.map(p=>p.every(j=>bw(Fs,vals,gate,j))?1:0).join("");
  }).join("|"))).size;
}
let rows=0,groups=0,separated=0;
for(let v=0;v<16**3;++v){
  const Fs=[v&15,v>>4&15,v>>8&15], sets=[[0],[1,2]];
  const full=[0,1,2];
  for(let g=0;g<2;++g) {
    for(const T of [[],...sets,full]){
      assert.equal(actual(Fs,T,g),pred(Fs,T,g));++rows;
    }
    const expected=sets.reduce((p,T)=>p*pred(Fs,T,g),1);
    assert.equal(exactVector(Fs,sets,g),expected);++groups;
    if(pred(Fs,full,g)<expected)++separated;
  }
}
assert(separated>0);
console.log("literal global profile equivalence",rows,"cases; recipient-vector",groups,"cases;",separated,"strict distinction");

let boundary=0;
for(let d=2;d<=12;++d)for(let ell=1;ell<=d;++ell)for(let k=ell+1;k<=d;++k){
  const a=k-ell-1, safe=x=>(x>=k||x+ell<k);
  assert(safe(0)&&safe(d)&&safe(a)&&!safe(a+1));++boundary;
}
let aliases=0,probes=0,asym=0;
for(let n=1;n<=10;++n)for(let b=0;b<=n;++b){
  const S=Array.from({length:1<<n},(_,x)=>x).filter(x=>pc(x)<=b), N=S.length;
  let P=1, v=1;
  for(let k=1;k<=b;++k){v=v*(n-k+1)/k;P+=v;}
  assert.equal(N,P);
  assert.equal(new Set(S.map(x=>S.map(y=>x===y?"1":"0").join(""))).size,N);++aliases;
  const T=S.filter(x=>x%3!==1);
  const predicted=T.length+ +(T.length<S.length);
  assert.equal(new Set(S.map(x=>T.map(y=>x===y?"1":"0").join(""))).size,predicted);
  ++asym;
  if(b>=1)for(let j=0;j<n;++j)for(let g=0;g<2;++g){
    assert(S.includes(1<<j));++probes;
  }
}
console.log("threshold",boundary,"cases; sparse and asymmetric equality",aliases,asym,"literal alphabets;",probes,"unread-cell witnesses");
const v=1+600+600*599/2+600*599*598/6;
assert.equal(v,36000501);assert.equal(Math.ceil(Math.log2(v)),26);

let hashes=0;
for(let x=0;x<8;++x)for(let y=0;y<8;++y)if(x!==y){
  let coll=0;
  for(let seed=0;seed<64;++seed){
    function h(m){
      let a=0;
      for(let j=0;j<3;++j)if(m>>j&1)a^=seed>>(2*j)&3;
      return a;
    }
    if(h(x)===h(y))++coll;
  }
  assert.equal(coll,16);++hashes;
}
console.log("post-freeze public fingerprint exact collision 16/64 for",hashes,"unequal pairs");
