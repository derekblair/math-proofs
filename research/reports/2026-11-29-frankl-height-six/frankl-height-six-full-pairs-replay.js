function testFamily(closed,n,r){
  const ordered=[...closed].sort((a,b)=>a-b);
  const rank=new Map();
  for(const x of ordered){
    let d=0;
    for(const y of ordered){
      if(y>=x)break;
      if((x&y)===y)d=Math.max(d,rank.get(y)+1);
    }
    if(d>5)throw Error("generated height");
    rank.set(x,d);
  }
  const rMask=(1<<r)-1;
  const B=m=>1+m+m*(m-1)/2;
  const pop=x=>{let k=0;while(x){x&=x-1;k++;}return k;};
  const triples=new Set();
  let blocks=0,largeBlocks=0,actual=0;
  for(const p of ordered){
    const k=pop(p&rMask);
    if(k>=4)actual+=k*(k-1)*(k-2)*(k-3)/24;
    if(rank.get(p)!==3||k<3)continue;
    blocks++;
    if(k>=4)largeBlocks++;
    for(let a=0;a<r;a++)for(let b=a+1;b<r;b++)for(let c=b+1;c<r;c++){
      const mask=(1<<a)|(1<<b)|(1<<c);
      if((mask&p)!==mask)continue;
      if(triples.has(mask))throw Error("overlapping triple packing");
      triples.add(mask);
    }
  }
  let summed=0,rankThree=0,rankOther=0;
  for(let a=0;a<r;a++)for(let b=a+1;b<r;b++)for(let c=b+1;c<r;c++)for(let d=c+1;d<r;d++){
    const mask=(1<<a)|(1<<b)|(1<<c)|(1<<d);
    const fiber=ordered.filter(x=>(x&mask)===mask);
    if(!fiber.length)continue;
    const hull=fiber.reduce((a,b)=>a&b);
    if(rank.get(hull)===3){
      if(fiber.length>B(n-pop(hull)))throw Error("rank three cap");
      rankThree++;
    }else{
      if(rank.get(hull)<4||fiber.length>n-3)throw Error("rank four cap");
      rankOther++;
    }
    summed+=fiber.length;
  }
  if(actual!==summed)throw Error("moment mismatch");
  const c3=r*(r-1)*(r-2)/6,c4=c3*(r-3)/4;
  let max=0;
  for(let k=4;k<=r&&k<n;k++)max=Math.max(max,(k-3)*B(n-k));
  if(actual>c4*(n-3)+c3*max/4)throw Error("packed moment upper bound");
  return [blocks,largeBlocks,rankThree,rankOther];
}


let seed=351367;
function random(max){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  return (seed>>>8)%max;
}
const totals=[0,0,0,0];
for(let sample=0;sample<1200;sample++){
  const n=7+random(8),r=4+random(n-3),full=(1<<n)-1;
  const family=new Set([0]);
  for(let a=0;a<r;a++){
    family.add(1<<a);
    for(let b=0;b<a;b++)family.add((1<<a)|(1<<b));
  }
  if(sample%3===0){
    const k=Math.min(n-1,5+random(n-4));
    const large=(1<<k)-1;
    family.add(large);
    for(let a=k;a<n;a++){
      const above=large|(1<<a);
      if(above!==full)family.add(above);
    }
  }else{
    for(let j=0;j<30;j++){
      let x=0;
      const k=2+random(4);
      for(let a=0;a<k;a++)x|=1<<random(n);
      family.add(x);
    }
  }
  let grew=true;
  while(grew){
    grew=false;
    for(const a of family)for(const b of family){
      if(family.has(a&b))continue;
      family.add(a&b);grew=true;
    }
  }
  const observed=testFamily(family,n,r);
  observed.forEach((count,i)=>totals[i]+=count);
}
let identities=0;
for(let n=13n;n<=20000n;n++){
  const s=n-13n;
  const gap=8n*(n-2n)*(n-4n)*(n-6n)-27n*(n-3n)**2n-2n*(n-2n)**3n;
  const expanded=6n*s**3n+123n*s**2n+646n*s+182n;
  if(gap!==expanded||gap<=0n)throw Error("positive diagonal");
  const j=n-2n, x=n/3n;
  if(4n*j**3n-27n*x*(j-x)**2n!==(j-3n*x)**2n*(4n*j-3n*x))throw Error("cubic identity");
  const p=n%(2n*s+7n),q=(n+5n)/4n;
  if(27n*(p+q)**4n-16n*q*(2n*p+q)**3n!==(p-q)**2n*(27n*p*p+34n*p*q+11n*q*q))throw Error("quartic identity");
  identities+=3;
}
console.log({families:1200,rankThreeBlocks:totals[0],largeBlocks:totals[1],rankThreeQuadruples:totals[2],rankOtherQuadruples:totals[3],identities});
