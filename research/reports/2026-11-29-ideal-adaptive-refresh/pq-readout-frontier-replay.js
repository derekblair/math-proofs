let cases=0, parity=0;
for(const n of [2,4,8]){
 const W=Array(n).fill(0);
 function rec(i){
  if(i<n){ for(let j=0;j<=2;j++){W[i]=j;rec(i+1);}return; }
  const sum=W.reduce((a,b)=>a+b,0), m=W.filter(x=>x>0).length; if(!sum)return;
  let tv=0, overlapSum=0, osc=0;
  for(let s=0;s<n;s++){
   const overlap=W.reduce((a,x,i)=>a+Math.min(x,W[i^s]),0);
   overlapSum+=overlap; tv=Math.max(tv,sum-overlap);
  }
  for(let c=0;c<2**n;c++){
   const scores=W.map((_,s)=>W.reduce((z,w,x)=>z+((c>>(x^s))&1)*w,0));
   osc=Math.max(osc,Math.max(...scores)-Math.min(...scores));
  }
  if(osc!==tv || overlapSum>m*sum || (n-1)*tv<(n-m)*sum)throw Error("frontier");
  if([0,1].some(j=>W.every((w,x)=>!w||(x&1)===j))){
   if(tv!==sum)throw Error("parity");
   parity++;
  }
  cases++;
 }
 rec(0);
}
for(let b=0;b<=20;b++)for(let l=0;l<=b;l++)for(let d=0;d<=20;d++){
 if((2**d+1<=2**(b-l+1))!==(d+l<=b))throw Error("threshold");
}
console.log({cases,parity,thresholds:4851});