function affineExample(q){
  const mod=x=>((x%q)+q)%q;
  const side=q*q,points=2*side,one=x=>1n<<BigInt(x);
  const lineLists=[[],[]];
  for(let s=0;s<2;s++){
    for(let x=0;x<q;x++){
      let l=0n;for(let y=0;y<q;y++)l|=one(s*side+x*q+y);
      lineLists[s].push(l);
    }
    for(let m=0;m<q;m++)for(let c=0;c<q;c++){
      let l=0n;
      for(let x=0;x<q;x++)l|=one(s*side+x*q+mod(m*x+c));
      lineLists[s].push(l);
    }
  }
  const closed=new Set([0n]);
  for(let a=0;a<points;a++)closed.add(one(a));
  for(let a=0;a<side;a++)for(let b=side;b<points;b++)closed.add(one(a)|one(b));
  for(let s=0;s<2;s++){
    for(const L of lineLists[s]){
      closed.add(L);
      for(let i=0;i<side;i++)closed.add(L|one((1-s)*side+i));
    }
  }
  const all=[...closed];
  const occurrences=Array(points).fill(0);
  const ranks=new Map([[0n,0]]);
  for(let a=0;a<points;a++)ranks.set(one(a),1);
  for(let a=0;a<side;a++)for(let b=side;b<points;b++)ranks.set(one(a)|one(b),2);
  for(let s=0;s<2;s++)for(const L of lineLists[s]){
    ranks.set(L,2);
    for(let i=0;i<side;i++)ranks.set(L|one((1-s)*side+i),3);
  }
  for(const x of all)for(let a=0;a<points;a++)if(x&one(a))occurrences[a]++;
  const targetSize=3*q**4+2*q**3+4*q*q+2*q+1;
  const targetFreq=q**3+3*q*q+2*q+2;
  if(closed.size!==targetSize||occurrences.some(c=>c!==targetFreq))throw Error("frequency formula");
  let pairs=0;
  if(q<=5){
    for(let i=0;i<all.length;i++)for(let j=0;j<i;j++){
      const a=all[i],b=all[j],x=a&b;
      if(!closed.has(x))throw Error("intersection closure");
      if((x===a&&ranks.get(a)>=ranks.get(b))||(x===b&&ranks.get(b)>=ranks.get(a)))throw Error("rank monotonicity");
      pairs++;
    }
  }else{
    let seed=885769;const pick=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%all.length;};
    for(let i=0;i<25000;i++){
      const a=all[pick()],b=all[pick()];
      if(!closed.has(a&b))throw Error("sampled closure");
      pairs++;
    }
  }
  return {q,points,members:all.length,pointFrequency:targetFreq,pairs};
}
console.log([2,3,5,7,11].map(affineExample));

const n=2000000n;
// For d<=n/20, n-2d-1 - 32(d^2+n)/(n-d) > 81n/100.
const numerator=9n*n*95n - 10n*8n*n - 10n*95n - 10n*3200n;
const denominator=950n;
if(100n*numerator<=81n*n*denominator)throw Error("cross-pair margin");
if(n<=125n**3n||7n*125n*20n<=405n*40n)throw Error("heavy-block bound");
if(800n*n+32000n>=810n*n)throw Error("trace capacity");
if(3n*90n>19n*n/20n-1n)throw Error("four-point margin");
if(256n*1000n<=343n*625n)throw Error("frequency cube");
console.log({exactExteriorConstants:true});

const m=100000000n;
if(9n*m*m<=24525n*m+22500n || 2n*m<=800n)throw Error("ten percent rational margins");
if(m<=460n**3n||8n*37n**4n<=50n**4n||460n*10n<=8n*405n)
  throw Error("ten percent high-block threshold");
console.log({exactTenPercentConstants:true});
