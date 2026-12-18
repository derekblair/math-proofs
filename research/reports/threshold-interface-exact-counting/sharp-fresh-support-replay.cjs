function choose(n,k){let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v}
const c=r=>choose(r+1,Math.floor((r+1)/2));
let maximum=[1n,0n];
for(let h=2;h<=512;h++){
  let best=c(h);
  for(let r=2;r<=h-2;r++){let v=c(r)*maximum[h-r];if(v>best)best=v}
  maximum[h]=best;
  if(best!==(h===6?36n:c(h)))throw Error("composition max");
}
let seed=927;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32}
function valid(r,s){let z=r.c;for(let i=0;i<r.a.length;i++)if(s>>i&1)z+=r.a[i];return z===0||z===r.den}
function count(rows,n){
  let H=0,seq=[];
  for(;;){
    let r=rows.find(r=>r.a.filter((v,i)=>v!==0&&!(H>>i&1)).length>=2);
    if(!r)break;
    let fresh=[];for(let i=0;i<n;i++)if(r.a[i]!==0&&!(H>>i&1)){fresh.push(i);H|=1<<i}
    seq.push({r,fresh});
  }
  let partial=[0],cap=1n,expanded=0;
  for(let {r,fresh} of seq){
    let next=[];
    for(let s of partial)for(let t=0;t<2**fresh.length;t++){
      let v=s;for(let j=0;j<fresh.length;j++)if(t>>j&1)v|=1<<fresh[j];
      expanded++;
      if(valid(r,v))next.push(v);
    }
    partial=next;cap*=c(fresh.length);
    if(BigInt(partial.length)>cap)throw Error("prefix cap");
  }
  let free=Array.from({length:n},(_,i)=>i).filter(i=>!(H>>i&1));
  let total=0n;
  for(let s of partial){
    let ok=true,allow=Array(n).fill(3);
    for(let r of rows){
      let f=free.filter(i=>r.a[i]!==0);
      if(f.length>1)throw Error("non-unary");
      if(!f.length){if(!valid(r,s)){ok=false;break}}
      else{
        let x=f[0];allow[x]&=(valid(r,s)?1:0)|(valid(r,s|(1<<x))?2:0);
        if(!allow[x]){ok=false;break}
      }
    }
    if(ok){let ways=1n;for(let x of free)ways*=BigInt(allow[x]===3?2:1);total+=ways}
  }
  let h=n-free.length;
  if(h&&total*(1n<<BigInt(h))>maximum[h]*(1n<<BigInt(n)))throw Error("sharp density");
  return{total,h,expanded,cap};
}
let fixtures=0,literal=0,expanded=0,positive=0,sharp=0;
for(let t=0;t<1500;t++){
  let n=1+Math.floor(rnd()*12),m=Math.floor(rnd()*12),rows=[];
  for(let j=0;j<m;j++)rows.push({den:1+Math.floor(rnd()*3),c:Math.floor(rnd()*7)-3,a:Array.from({length:n},()=>rnd()<.65?0:Math.floor(rnd()*7)-3)});
  let result=count(rows,n),b=0n;
  for(let s=0;s<2**n;s++)if(rows.every(r=>valid(r,s)))b++;
  if(b!==result.total)throw Error("count");
  if(b)positive++;
  if(result.h&&b*(1n<<BigInt(result.h))===maximum[result.h]*(1n<<BigInt(n)))sharp++;
  fixtures++;literal+=2**n;expanded+=result.expanded;
}
// All sharp examples through h=18, including the two disjoint three-bit rows.
for(let h=2;h<=18;h++){
  let row={den:1,c:-Math.floor(h/2),a:Array(h).fill(1)};
  let rows=h===6?[{den:1,c:-1,a:[1,1,1,0,0,0]},{den:1,c:-1,a:[0,0,0,1,1,1]}]:[row];
  let r=count(rows,h);
  if(r.h!==h||r.total!==maximum[h])throw Error("not sharp");
}
console.log({compositionTotals:511,fixtures,positive,literal,expanded,sharp,exactExtremizers:17,status:"PASS"});
