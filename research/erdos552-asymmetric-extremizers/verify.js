"use strict";
const Q=64, modulus=0x43;
function mul(a,b) {
  let c=0;
  while (b) {
    if (b&1) c^=a;
    b>>=1;
    a<<=1;
    if (a&Q) a^=modulus;
  }
  return c;
}
const range=[...Array(Q).keys()];
const sq=range.map(x=>mul(x,x));
const fourth=sq.map(x=>sq[x]);
const subfield=range.filter(x=>fourth[x]===x);
const tr=range.map(x=>x^fourth[x]^fourth[fourth[x]]);
const star=range.map(x=>range.map(y=>mul(x,y)^sq[mul(x,tr[y])^mul(y,tr[x])]));
let tested=0, central=0;
for (const k of subfield.filter(Boolean)) {
  const inverse=subfield.find(a=>mul(a,k)===1);
  for (const b of range) for (const c of range) {
    tested++;
    // Compare an infinite slope's image and its vertical polar's image.
    if ((mul(inverse,0)^mul(inverse,c)) !== b ||
        (mul(inverse,1)^mul(inverse,c)) !== (mul(k,1)^b)) continue;
    let preserves=true;
    for (const u of range) {
      // Compare intercepts of the finite polar and the image of its pole.
      const left=star[mul(inverse,u^c)][b];
      const right=star[c][mul(k,u)];
      if (left!==right) { preserves=false; break; }
    }
    if (preserves) {
      central++;
      if (k!==1||b||c) throw Error("extra centralizer element");
    }
  }
}
if (central!==1) throw Error("missing centralizer representative");
const infinity=Q;
const pairs=[];
for (const a of range) {
  pairs.push([a,infinity]);
  for (let b=a+1;b<Q;b++) pairs.push([a,b]);
}
const orbitKeys=new Set();
const stabilizers={};
function record(tag,a,b) {
  const image=(label,t)=>label===infinity?label:label^t;
  const normalize=(a,b)=>tag==="AA"&&a>b?[b,a]:[a,b];
  const orbit=range.map(t=>normalize(image(a,t),tag==="AA"?image(b,t):b));
  const base=normalize(a,b).join(",");
  const key=tag+":"+orbit.map(x=>x.join(",")).sort()[0];
  if (orbitKeys.has(key)) return;
  orbitKeys.add(key);
  const size=orbit.filter(z=>z.join(",")===base).length;
  stabilizers[size]=(stabilizers[size]||0)+1;
}
for (const [a,b] of pairs) record("AA",a,b);
for (const a of [...range,infinity]) record("nucleus",a,0);
for (let x=1;x<Q;x++) {
  record("finite-neighbor",0,x);
  record("infinite-neighbor",infinity,x);
}
if (orbitKeys.size!==3*Q || stabilizers[1]!==Q+1 ||
    stabilizers[2]!==Q-1 || stabilizers[Q]!==Q) throw Error("incorrect orbits");
console.log(JSON.stringify({tested,central,orbits:orbitKeys.size,stabilizers}));
