// Exact disjoint deficit-13 count for a one-position centered median-order embedding.
const excess=11;
function choose(n,k){
 let value=1n;
 for(let i=1;i<=k;i++)value=value*(n-BigInt(i-1))/BigInt(i);
 return value;
}
function coefficients(types,limit){
 const result=[1n];
 for(let n=1;n<=limit;n++){
  let sum=0n;
  for(let j=1;j<=n;j++){
   let divisorSum=0n;
   for(let k=1;k<=j;k++)if(j%k===0)divisorSum+=BigInt(k)*(types[k]||0n);
   sum+=result[n-j]*divisorSum;
  }
  if(sum%BigInt(n)!==0n)throw Error("Euler transform divisibility");
  result[n]=sum/BigInt(n);
 }
 return result;
}
const rooted=[0n,1n];
for(let b=2;b<=excess+1;b++)rooted[b]=coefficients(rooted.map(x=>2n*x),b-1)[b-1];
function pathCount(b){
 return (BigInt(b)*2n**BigInt(b-1)+(b%2?2n**BigInt((b-1)/2):0n))/2n;
}
function profiles(inward){
 const groups=[];
 const max=excess+(inward?1:0);
 for(let b=inward?3:1;b<=max;b++){
  const paths=pathCount(b);
  const exceptional=[3,5,7].includes(b)?BigInt(b+1):0n;
  const regular=paths-exceptional;
  if(!inward&&regular)groups.push({b,delta:0,count:regular});
  if(exceptional)groups.push({b,delta:1,count:exceptional});
  const other=rooted[b]-paths;
  if(other)groups.push({b,delta:Math.ceil((11*b-23)/7),count:other});
 }
 const accepted=Array(excess+1).fill(0n), totals=[...accepted];
 const occupied=[];
 function visit(index,spend,count){
  if(index===groups.length){
   totals[spend]+=count;
   const singletonCount=inward?12-occupied.length:1;
   const total=occupied.reduce((a,g)=>a+g.b,singletonCount);
   const byDelta=[...occupied].sort((a,b)=>b.delta-a.delta);
   let placed=0;
   for(const g of byDelta){
    placed+=g.b;
    if(placed+g.delta>total)return;
   }
   if(inward&&spend===11&&occupied.length===2)return; // old four grouped buckets, only if outward extras=0.
   accepted[spend]+=count;
   return;
  }
  const g=groups[index],weight=g.b-Number(inward);
  for(let k=0;k*weight+spend<=excess;k++){
   if(k)occupied.push(g);
   visit(index+1,spend+k*weight,count*choose(g.count+BigInt(k)-1n,k));
  }
  occupied.length-=Math.floor((excess-spend)/weight);
 }
 visit(0,0,1n);
 return {accepted,totals};
}
const I=profiles(true),O=profiles(false);
const controlI=coefficients([0n,0n,...rooted.slice(3).map((r,i)=>r-pathCount(i+3)+([3,5,7].includes(i+3)?BigInt(i+4):0n))],excess);
const controlO=coefficients(rooted,excess);
for(let i=0;i<=excess;i++)if(I.totals[i]!==controlI[i]||O.totals[i]!==controlO[i])throw Error("inventory mismatch");
const additions=I.accepted.map((count,i)=>count*O.accepted[excess-i]);
const add=additions.reduce((a,b)=>a+b,0n);
const old=18_886_764n, higher=7_365_652n, totalStrict=30_950_745n;
console.log(JSON.stringify({rooted,I,O,additions,add,newStrict:old+add,newTotal:old+higher+add,remaining:totalStrict-old-add},(_,v)=>typeof v==="bigint"?String(v):v));