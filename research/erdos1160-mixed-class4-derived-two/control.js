"use strict";
const assert=(x,m)=>{if(!x)throw Error(m);};
const bit=Array.from({length:5},()=>Array(5).fill(0));
let nbits=0;
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)bit[i][j]=1<<nbits++;
const rule=[];
for(let i=0;i<5;i++)for(let k=i+1;k<5;k++)for(let j=k+1;j<5;j++)
  rule.push([bit[i][k],bit[k][j],bit[i][j]]);
function mul(a,b){let r=a^b;for(const [x,y,z] of rule)if((a&x)&&(b&y))r^=z;return r;}
const inv=Array.from({length:1<<nbits},(_,a)=>{let r=0;for(let i=0;i<7;i++)r=mul(r,a);return r;});
assert(inv.every((u,v)=>mul(u,v)===0&&mul(v,u)===0),"inverse");
const g=[0,1,2,3].map(i=>bit[i][i+1]), z=bit[0][4];
let mask=0, lmask=z;
const wb=[];
for(let i=0;i<5;i++)for(let j=i+2;j<5;j++)if(bit[i][j]!==z){
  mask|=bit[i][j];wb.push(bit[i][j]);if(j-i>=3)lmask|=bit[i][j];
}
const W=inv.map((_,i)=>i).filter(i=>!(i&~(mask|z))),L=W.filter(i=>!(i&~lmask));
const comm=(a,b)=>mul(mul(a,b),inv[mul(b,a)]);
const act=g.map(x=>inv.map((_,u)=>mul(mul(x,u),inv[x])));
const b=(i,j)=>comm(g[i],g[j]);
const span=xs=>{const r=new Set([0]);for(const x of xs)for(const y of [...r])r.add(x^y);return r;};
assert(W.length===64&&L.length===8,"dimensions");
const d=new Set(W.flatMap(u=>W.map(v=>comm(u,v))));
assert(d.size===2&&d.has(0)&&d.has(z),"actual W prime");
assert(L.every(u=>W.every(v=>comm(u,v)===0)),"W,L commute");
const lq=span(g.flatMap(x=>W.map(u=>comm(x,u)&mask)));
assert(lq.size===4&&L.every(u=>lq.has(u&mask)),"images generate projected L");
function check(i,j,t,m,ht){
  const u=b(i,j)^((m&1)?z:0),v=b(i,t)^((m&2)?z:0),s=b(j,t)^((m&4)?z:0);
  return mul(mul(u,act[j][v]),s)===mul(mul(act[i][s],v),act[t][u]^ht(u));
}
let swaps=0,tests=0;
for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let t=0;t<4;t++)
  if(new Set([i,j,t]).size===3)for(let m=0;m<8;m++){assert(check(i,j,t,m,()=>0),"untruncated swap");swaps++;}
const parity=m=>{let p=0;for(;m;m=m&(m-1))p^=1;return p;};
const local=[];
for(let t=0;t<4;t++){
  const T=[0,1,2,3].filter(i=>i!==t);
  const pairs=T.flatMap(i=>T.filter(j=>i<j).map(j=>[i,j]));
  const size=span(pairs.map(([i,j])=>b(i,j)&mask)).size;
  let good=0;
  for(let s=0;s<1<<wb.length;s++){
    const select=wb.reduce((r,x,i)=>r|(((s>>i)&1)?x:0),0);
    const h=u=>parity(u&select)?z:0;
    // Kernel and homomorphism laws checked on the actual nonabelian W.
    assert(new Set(W.map(u=>act[t][u]^h(u))).size===W.length,"lift bijective");
    assert(W.every(u=>W.every(v=>h(mul(u,v))===(h(u)^h(v)))),"central twist homomorphism");
    const ok=pairs.every(([i,j])=>h(b(i,j))===0);
    if(ok)good++;
    for(let m=0;m<8;m++){
      assert(pairs.every(([i,j])=>check(i,j,t,m,h))===ok,"lift constraints independent of b lift");
      tests++;
    }
  }
  assert(good*size===32,"quotient hom count");local.push(good);
}
console.log("UT5(F2): |W|=64, |[W,W]|=2, |L|=8, |L/[W,W]|=4");
console.log("untruncated swaps with central toggles:",swaps);
console.log("lift-ambiguity tests:",tests,"compatible actions by external index:",local.join(","));
const N=1273n,D=18n*101n*4n*6n*800n;
assert(N+1n<2048n&&(N+2n)**800n<2n*(N+1n)**800n,"log upper");
const gap=n=>D/18n*n*n-D/4n*101n*n-D/101n*2n*n*n-D/6n*121n*n-D*(11n+77n)-D/800n*7n*(n-N);
assert(gap(N)>2n*D && gap(N+1n)>gap(N) && D/18n>D/101n*2n,"increasing gap above two");
assert(1024n>=800n&&800n===2n*20n**2n,"sqrt(2*n) <= n/20");
assert((20n-6n)*1024n>=2n*120n,"core seats");
assert(10n*(1024n-6n)>36n*41n,"positive remaining swap range");
assert(5503n===50n+410n+5043n,"rank parabola constants");
assert(12n*3200n+5503n*4n+103n**2n<=45n*1600n,"linear allowance");
assert((64n-35n)*1024n*6n>864n*7n,"low d absorption");
console.log("exact tail inequalities: PASS; n >= 1273; no finite group survey");
