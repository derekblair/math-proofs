"use strict";
function choose(n,k) {
  if (!Number.isInteger(k)||k<0||k>n) return 0;
  let result=1;
  for(let i=1;i<=k;i++) result=result*(n-i+1)/i;
  return result;
}
function starExpected(q,k) {
  const subsets=d=>[k,k-1].reduce((sum,a)=>sum+choose(q/d,a/d),0);
  const rank2=(q-1)*(q-2)/6;
  const exact4=rank2*subsets(4);
  const exact2=(q-1)*subsets(2)-3*exact4;
  return [((subsets(1)-exact2-exact4)/q),2*exact2/q,4*exact4/q];
}
for(const q of [8,16]) {
  const orbitCounts=[];
  for(let k=2;k<=7;k++) {
    const representatives=new Map();
    for(let mask=0;mask<(1<<(q+1));mask++) {
      const ext=Boolean(mask&(1<<q));
      const set=[];
      for(let x=0;x<q;x++) if(mask&(1<<x)) set.push(x);
      if(set.length+Number(ext)!==k) continue;
      let min=mask;
      let stabilizer=0;
      for(let t=0;t<q;t++) {
        let translated=ext?1<<q:0;
        for(const x of set) translated|=1<<(x^t);
        min=Math.min(min,translated);
        if(translated===mask) stabilizer++;
      }
      representatives.set(min,stabilizer);
    }
    const counts=[1,2,4].map(d=>[...representatives.values()].filter(x=>x===d).length);
    if(JSON.stringify(counts)!==JSON.stringify(starExpected(q,k))) throw Error("star calculation");
    orbitCounts.push(counts);
  }
  console.log(JSON.stringify({q,orbitCounts}));
}

for(const [q,modulus] of [[8,0xb],[16,0x13],[64,0x43]]) {
  function mul(a,b) {
    let c=0;
    while(b) {
      if(b&1) c^=a;
      b>>=1;
      a<<=1;
      if(a&q) a^=modulus;
    }
    return c;
  }
  function trace4(x) {
    const fourth=y=>mul(mul(y,y),mul(y,y));
    return x^fourth(x)^fourth(fourth(x));
  }
  function prod(x,y) {
    if(q!==64)return mul(x,y);
    const delta=mul(x,trace4(y))^mul(y,trace4(x));
    return mul(x,y)^mul(delta,delta);
  }
  const triangles=[];
  const oneInfinity=[];
  for(let x=1;x<q;x++) {
    oneInfinity.push([x,prod(x,x)]);
    for(let y=x+1;y<q;y++) for(let z=y+1;z<q;z++) {
      const second=prod(x,y),third=prod(x,z);
      if((second^third)===prod(y,z)) triangles.push([x,y,z,second,third]);
    }
  }
  if(triangles.length!==(q-1)*(q-2)/6||oneInfinity.length!==q-1)throw Error("triangle orbits");
  let withExtra=0;
  for(const tri of triangles) {
    const excluded=new Set([0,tri[3],tri[4]]);
    if(excluded.size!==3)throw Error("absolute neighbors");
    withExtra+=q+1-excluded.size;
  }
  for(const [slope,delta] of oneInfinity) {
    if(!slope||!delta)throw Error("degenerate stabilizer");
    const seen=new Set();
    for(let v=1;v<q;v++) if(v!==delta) seen.add(Math.min(v,v^delta));
    if(seen.size!==(q-2)/2)throw Error("extra-absolute orbit");
    withExtra+=seen.size;
  }
  if(withExtra!==(q-1)*(q-2)*(q+1)/6)throw Error("eighth deletion");
  console.log(JSON.stringify({q,affine:triangles.length,oneInfinity:oneInfinity.length,withExtra}));
}
