"use strict";
const assert = require("node:assert/strict");
const choose=(n,k)=>{
  if(k<0||k>n)return 0n;
  let z=1n;
  for(let i=1;i<=k;i++)z=z*BigInt(n-i+1)/BigInt(i);
  return z;
};
let weak=0,tested=0,atoms=0,sharpened=0;
for(let m=2;m<=11;m++)for(let s=1;s<=6;s++){
  let a=Array.from({length:s},()=>Array(m).fill(0n)),tot=0n;
  function go(v,lo){
    if(v.length===s){tot++;for(let j=0;j<s;j++)a[j][v[j]]++;return;}
    for(let j=lo;j<m;j++)go([...v,j],j);
  }
  go([],0);weak+=Number(tot);
  assert(tot===choose(m+s-1,s));
  for(let y=0;y<m;y++)for(let d=1;d<=s;d++){
    const atom=a[d-1][y];
    assert.equal(atom,choose(y+d-1,d-1)*choose(m+s-y-d-1,s-d));tested++;
    if(s>=2&&y>0&&y<m-1){
      const t=BigInt(m-1),u=BigInt(s),D=(t+u-1n)*(t+u-2n);
      assert(atom*(t+u)*D<=tot*u*(D-(u-1n)*t));atoms++;
    }
  }
}
for(let t=2n;t<=150n;t++)for(let r=2n;r<=100n;r++){
  if(!(t>r&&t*(t-1n)*(t-2n)>2n*r*(r-1n)*(r-2n)))continue;
  assert(3n*(t) > 2n*t+r); // endpoint bound t/(2t+r)>1/3.
  for(let s=2n;s<=r;s++){
    const D=(t+s-1n)*(t+s-2n);
    assert(3n*s*(D-(s-1n)*t)<(t+s)*D);sharpened++;
  }
}
console.log({weak,tested,atoms,sharpened});
