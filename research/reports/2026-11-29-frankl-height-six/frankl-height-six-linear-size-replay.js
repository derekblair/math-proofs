function testPlanes(family,n,stats){
  const sets=[...family].sort((a,b)=>a-b),U=(1<<n)-1;
  const sizes=new Map(),rank=new Map();
  const size=x=>{let y=0;for(;x;x&=x-1)y++;return y;};
  for(const x of sets){
    const sz=size(x);sizes.set(x,sz);
    let d=0;
    for(const y of sets){
      if(y>=x)break;
      if((x&y)===y)d=Math.max(d,rank.get(y)+1);
    }
    if(d>5)return false;
    rank.set(x,d);
  }
  const ranks=sets.filter(x=>rank.get(x)===3),lines=sets.filter(x=>rank.get(x)===2);
  const exact=sets.filter(x=>sizes.get(x)===2);
  const K=Math.max(2,...lines.map(x=>sizes.get(x)));
  const ones=Array.from({length:n},(_,i)=>1<<i);
  for(let i=0;i<ranks.length;i++)for(let j=0;j<i;j++){
    const p=ranks[i],q=ranks[j];
    const pSet=sets.filter(x=>(x&p)===p),qSet=sets.filter(x=>(x&q)===q);
    const common=sets.filter(x=>(x&(p|q))===(p|q));
    const remainder=sets.filter(x=>(x&p)!==p&&(x&q)!==q);
    if(common.length>n-3||size(p&q)>K)throw Error("pair rank cap");
    const pOnly=ones.filter(x=>(p&x)&&!(q&x)),qOnly=ones.filter(x=>(q&x)&&!(p&x));
    for(const x of ones.filter(x=>!((p|q)&x))){
      const occur=sets.filter(y=>y&x).length;
      if(occur>remainder.length+2*(n-3))throw Error("outside coordinate");
      stats.outside++;
    }
    stats.planePairs++;
    if((p|q)!==U)continue;
    stats.covers++;
    if(common.length)throw Error("container of cover");
    let dirty=0;
    for(const a of pOnly)for(const b of qOnly){
      if(remainder.some(x=>(x&(a|b))===(a|b))){
        dirty++;continue;
      }
      stats.clean++;
      const topP=pSet.filter(x=>x&b).length,topQ=qSet.filter(x=>x&a).length;
      const pb=exact.filter(e=>(e&q)===e&&(e&b)).length;
      const qa=exact.filter(e=>(e&p)===e&&(e&a)).length;
      if(2*topP>1+size(q)+pb||2*topQ>1+size(p)+qa)throw Error("cross capacity");
      const direct=sets.filter(x=>(x&(a|b))===(a|b)).length;
      if(direct!==topP+topQ)throw Error("clean cross count");
    }
    if(dirty>remainder.length*K*K)throw Error("dirty budget");
    stats.dirty+=dirty;
  }
  return true;
}


const stats={families:0,planePairs:0,covers:0,outside:0,clean:0,dirty:0};
let seed=2807817;
function random(max){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  return (seed>>>8)%max;
}
for(let v=0;v<850;v++){
  const n=7+random(7),U=(1<<n)-1,cut=3+random(n-5);
  const left=(1<<cut)-1, right=(U^left)|(v%3===0?1:0);
  const p=left,q=v%4===0?right^(1<<(n-1)):right;
  const family=new Set([0,p,q,3,(1<<cut)|(1<<(cut+1))]);
  for(let i=0;i<n;i++)family.add(1<<i);
  for(let i=0;i<26;i++){
    const a=1<<random(n),b=1<<random(n),x=a|b;
    family.add(x);
    if((x&p)===x&&random(4)===0&&((q|x)!==U))family.add(q|x);
    if((x&q)===x&&random(4)===0&&((p|x)!==U))family.add(p|x);
  }
  let changed=true;
  while(changed){
    changed=false;
    for(const a of family)for(const b of family){
      if(family.has(a&b))continue;
      family.add(a&b);changed=true;
    }
  }
  if(testPlanes(family,n,stats))stats.families++;
}
let best=0n;
const base=600n;
for(let i=0n;i<=base;i++) {
  const val=i**4n*(base-i)**2n;
  if(val>best)best=val;
}
if(729n*best!==16n*base**6n)throw Error("one-plane maximum");
const T=1000000000n,K=7n,C=8n*K*K;
if(C*C<=32n*K**3n||T<=C)throw Error("clean comparison");
console.log(stats);

const thresholdChecks=100;
for(let K=2n;K<2n+BigInt(thresholdChecks);K++){
  const A=1024n*K*K, n=4n*A*A, ratio=10n;
  if(A*A<=32n*K**3n)throw Error("two plane cutoff");
  if(n<48n||n*n<64n*K*K)throw Error("moment simplification");
  if(2n*A*A*2n>n)throw Error("small residual capacity");
  for(let z=4n;z<=20n;z++){
    // z is sqrt(t/n) on the test grid.
    const t=n*z*z, H=A*z;
    if(t<ratio*n)continue;
    const deltaNumer=K, deltaDenom=H-K;
    if(10n*deltaNumer>deltaDenom)throw Error("trace deficit");
    if((deltaDenom-3n*deltaNumer)*t<=5n*n*deltaDenom)throw Error("four point common count");
    if(n*H/8n<=4n*K**3n*t/H)throw Error("clean pair comparison");
  }
}
console.log({thresholdChecks});
