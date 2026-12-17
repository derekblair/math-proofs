function checkLines(closed,n){
  const sets=[...closed].sort((a,b)=>a-b);
  const rank=new Map(),all=(1<<n)-1;
  if(!closed.has(0)||closed.has(all))throw Error("normalization");
  for(let i=0;i<n;i++)if(!closed.has(1<<i))throw Error("missing singleton");
  function size(x){let k=0;for(;x;x&=x-1)k++;return k;}
  const choose2=k=>k*(k-1)/2,choose3=k=>choose2(k)*(k-2)/3,choose4=k=>choose3(k)*(k-3)/4;
  const B=k=>1+k+choose2(k);
  for(const x of sets){
    let r=0;
    for(const y of sets){
      if(y>=x)break;
      if((x&y)===y)r=Math.max(r,rank.get(y)+1);
    }
    if(r>5)throw Error("height");
    rank.set(x,r);
  }
  const lines=sets.filter(x=>rank.get(x)===2);
  let ell2=0,ell3=0,ell4=0,K=2;
  for(let i=0;i<lines.length;i++){
    for(let j=0;j<i;j++)if(size(lines[i]&lines[j])>1)throw Error("line intersection");
    const k=size(lines[i]);K=Math.max(K,k);
    ell2+=choose2(k);ell3+=choose3(k);ell4+=choose4(k);
  }
  if(ell2>choose2(n))throw Error("line packing");
  const contains=(x,y)=>(x&y)===y, collinear=x=>lines.some(p=>contains(p,x));
  const g=new Map(),q=new Map(),ones=new Map();
  function hull(x){
    const above=sets.filter(p=>contains(p,x));
    return [above.length?above.reduce((a,b)=>a&b):null,above.length];
  }
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
    const t=(1<<a)|(1<<b)|(1<<c);
    if(collinear(t))continue;
    const [p,len]=hull(t);
    if(!len)continue;
    if(rank.get(p)<3)throw Error("active triple");
    if(rank.get(p)===3)g.set(p,1+(g.get(p)??0));
  }
  let active=0,lineOnly=0,one=0,high=0,totalMoment=0;
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
    const bits=[1<<a,1<<b,1<<c,1<<d],w=bits.reduce((x,y)=>x|y);
    const bad=bits.filter(x=>collinear(w^x)).length;
    if(bad>=2){
      if(bad!==4||!collinear(w))throw Error("line-only quadruple");
      lineOnly++;
      continue;
    }
    if(bad===1)one++;
    const [p,len]=hull(w);
    if(!len)continue;
    active++;totalMoment+=len;
    if(rank.get(p)===3){
      if(len>B(n-size(p)))throw Error("rank-three capacity");
      q.set(p,1+(q.get(p)??0));
      if(bad)ones.set(p,1+(ones.get(p)??0));
    }else{
      if(rank.get(p)<4||len>n-3)throw Error("higher rank capacity");
      high++;
    }
  }
  if(lineOnly!==ell4||one>(n-3)*ell3)throw Error("exception count");
  const planes=sets.filter(x=>rank.get(x)===3);
  let testedPlanePairs=0, testedPlanes=0;
  const pointCounts=Array.from({length:n},(_,i)=>sets.filter(a=>a&(1<<i)).length);
  for(let i=0;i<planes.length;i++){
    const p=planes[i], k=size(p), current=sets.filter(x=>contains(x,p)).length;
    if(k>K){
      const min=Math.min(...pointCounts.filter((_,j)=>p&(1<<j)));
      if((k-K)*current < k*min-K*sets.length)throw Error("plane marginal bound");
      testedPlanes++;
    }
    for(let j=0;j<i;j++){
      const w=planes[j];
      if(size(p&w)>K)throw Error("intersection rank");
      const count=sets.filter(x=>contains(x,p|w)).length;
      if(count>n-3)throw Error("joint plane capacity");
      testedPlanePairs++;
    }
  }
  let worst=0;
  for(const [p,count] of q){
    const k=size(p);
    if(4*count>(k-3)*(g.get(p)??0)+(ones.get(p)??0))throw Error("active triple charge");
    worst=Math.max(worst,(k-3)*B(n-k));
  }
  if(totalMoment>choose4(n)*(n-3)+choose3(n)*worst/4+n*n*one/8)throw Error("global charge");
  return {lines:lines.length,long:lines.filter(x=>size(x)>=4).length,active,one,lineOnly,high,testedPlanePairs,testedPlanes};
}


let seed=633148;
function random(max){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  return (seed>>>8)%max;
}
const total={lines:0,long:0,active:0,one:0,lineOnly:0,high:0,testedPlanePairs:0,testedPlanes:0};
for(let sample=0;sample<1050;sample++){
 const n=7+random(8),full=(1<<n)-1,family=new Set([0]);
 for(let i=0;i<n;i++)family.add(1<<i);
 if(sample%3===0){
   const k=Math.min(n-1,4+random(n-3)),base=(1<<k)-1;
   family.add(base);
   for(let i=k;i<n;i++){
     const x=base|(1<<i);
     if(x!==full)family.add(x);
   }
 }else{
   for(let i=0;i<36;i++){
     const k=2+random(4);
     let x=0;
     for(let j=0;j<k;j++)x|=1<<random(n);
     family.add(x);
   }
 }
 let change=true;
 while(change){
   change=false;
   for(const a of family)for(const b of family){
     if(family.has(a&b))continue;
     family.add(a&b);change=true;
   }
 }
 const result=checkLines(family,n);
 for(const key of Object.keys(total))total[key]+=result[key];
}

const N=100000n,K=6n;
const mult=([a,b],[c,d])=>[a*c,b*d];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const less=([a,b],[c,d])=>a*d<c*b;
const lambda=[N*N-12n*N-192n,N*N];
const A=[3n*N-103n,100n*N];
const lower=mult([16n,27n],mult(lambda,A));
const upper=add(add([1n,64n],[1n,600n]),[3n*K+4n,N]);
if(!less(upper,lower))throw Error("finite moment comparison");
if(113n*3n*(N-1n)<=122n*300n)throw Error("three-plane contradiction");
let max=0n;
const M=500n;
for(let a=0n;a<=M;a++)for(let b=0n;a+b<=M;b++){
  const f=a**4n*(M-a)**2n+b**4n*(M-b)**2n;
  if(f>max)max=f;
}
if(32n*max!==M**6n)throw Error("plane packing arithmetic");
console.log({families:1050,...total,arithmeticGridPoints:125751});
