function checkPairMoments(closed,n){
  const sorted=[...closed].sort((x,y)=>x-y);
  const rank=new Map();
  for(const x of sorted){
    let d=0;
    for(const y of sorted){
      if(y>=x)break;
      if((x&y)===y)d=Math.max(d,rank.get(y)+1);
    }
    if(d>5)throw Error("height exceeds six");
    rank.set(x,d);
  }
  const edges=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
    const x=1<<a,y=1<<b;
    if(closed.has(x|y))edges.push([x|y,closed.has(x)||closed.has(y)]);
  }
  const good=edges.filter(e=>e[1]).map(e=>e[0]);
  const risky=edges.length-good.length,missing=n*(n-1)/2-good.length;
  if(2*risky>n)throw Error("noncertifying edges");
  const containsGood=x=>good.some(e=>(x&e)===e);
  const c3=k=>k*(k-1)*(k-2)/6;
  const c4=k=>c3(k)*(k-3)/4;
  const size=x=>{let k=0;while(x){x&=x-1;k++;}return k;};
  const B=m=>1+m+m*(m-1)/2;
  const blockTriples=new Map(), blockQuads=new Map(), blockSingle=new Map();
  let goodHigher=0,bad=0,goodCount=0,goodMoment=0,badMoment=0,maximumExcess=0,singleQuad=0;
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
    const t=(1<<a)|(1<<b)|(1<<c);
    if(!containsGood(t))continue;
    const above=sorted.filter(x=>(x&t)===t);
    if(!above.length)continue;
    const p=above.reduce((x,y)=>x&y);
    if(rank.get(p)<3)throw Error("triple rank");
    if(rank.get(p)===3)blockTriples.set(p,1+(blockTriples.get(p)??0));
  }
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
    const q=(1<<a)|(1<<b)|(1<<c)|(1<<d);
    const above=sorted.filter(x=>(x&q)===q);
    if(!containsGood(q)){
      bad++;
      badMoment+=above.length;
      continue;
    }
    if(!above.length)continue;
    goodCount++;
    const one=good.filter(e=>(q&e)===e).length===1;
    if(one)singleQuad++;
    const p=above.reduce((x,y)=>x&y);
    if(rank.get(p)===3){
      if(above.length>B(n-size(p)))throw Error("rank three fiber cap");
      blockQuads.set(p,1+(blockQuads.get(p)??0));
      if(one)blockSingle.set(p,1+(blockSingle.get(p)??0));
    }else{
      if(rank.get(p)<4||above.length>n-3)throw Error("higher fiber cap");
      goodHigher++;
    }
    goodMoment+=above.length;
  }
  for(const [p,qs] of blockQuads){
    const k=size(p),ts=blockTriples.get(p)??0;
    if(3*qs>(k-3)*ts+(blockSingle.get(p)??0))throw Error("triple charge");
    maximumExcess=Math.max(maximumExcess,(k-3)*B(n-k));
  }
  if(2*(3*bad+2*singleQuad)>missing*(missing-1))throw Error("shared missing-edge budget");
  if(6*bad>missing*(missing-1))throw Error("missing edge pairs");
  if(4*singleQuad>missing*(missing-1))throw Error("single-edge quadruple budget");
  if(goodMoment>c4(n)*(n-3)+c3(n)*maximumExcess/3+n*n*singleQuad/6)throw Error("moment upper");
  const shallow=sorted.filter(x=>size(x)<=2).length;
  if(badMoment>(closed.size-shallow)*bad)throw Error("bad moment upper");
  return {risky,bad,goodHigher,goodCount,singleQuad,blocks:blockQuads.size};
}


let seed=8244123;
function random(max){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  return (seed>>>8)%max;
}
const total={risky:0,bad:0,goodHigher:0,goodCount:0,singleQuad:0,blocks:0};
for(let sample=0;sample<1300;sample++){
  const n=7+random(8),full=(1<<n)-1,family=new Set([0]);
  const density=random(101);
  for(let a=0;a<n;a++){
    if(random(4)===0)family.add(1<<a);
    for(let b=0;b<a;b++)if(random(100)<density)family.add((1<<a)|(1<<b));
  }
  if(sample%4===0){
    const k=Math.min(n-1,5+random(n-4)),large=(1<<k)-1;
    family.add(large);
    for(let a=k;a<n;a++){
      const above=large|(1<<a);
      if(above!==full)family.add(above);
    }
  }else{
    for(let i=0;i<20;i++){
      let x=0;
      const k=2+random(4);
      for(let j=0;j<k;j++)x|=1<<random(n);
      family.add(x);
    }
  }
  let changed=true;
  while(changed){
    changed=false;
    for(const x of family)for(const y of family){
      if(family.has(x&y))continue;
      family.add(x&y);changed=true;
    }
  }
  const result=checkPairMoments(family,n);
  for(const key of Object.keys(total))total[key]+=result[key];
}

// Exact thresholds for n >= 2000 and at most 61n^2/500 missing pair deletions.
const x3=[1225043n,8000000n],unit=[497n,500n],beta=[489n,4000n];
const mult=([a,b],[c,d])=>[a*c,b*d];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const less=([a,b],[c,d])=>a*d<c*b;
const penalty=mult([4n,1n],mult(beta,beta));
const intercept=mult(mult(unit,x3),[79n,200n]);
const aFloor=[753n,2000n];
const slope=mult(mult(unit,aFloor),mult([2n,1n],x3));
const upper=add(add([8n,81n],mult(beta,beta)),[1n,2000n]);
if(!less(penalty,intercept)||!less(upper,slope))throw Error("rational margin");
console.log({families:1300,...total});
