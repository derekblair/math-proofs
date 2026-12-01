// Exact partition and predecessor checks for the order-28 deficit-sixteen bridge.
const U=[0,1,2,4,6,8,10,12,14,16,18,20,22,24,26,28],N=28,d=12;
const fails=[],rowCounts=Array(15).fill(0);
for(let e=0;e<=14;e++){
 function part(rem,min,J){
  if(!rem){
   if(J.length>d)return;
   rowCounts[e]++;
   let P=0;
   for(const b of J.slice().sort((a,b)=>(U[b]-b)-(U[a]-a))){
    P+=b;if(P+U[b]-b>d+e){fails.push([e,...J]);return;}
   }
   return;
  }
  for(let z=min;z<=rem;z++)part(rem-z,z,[...J,z+1]);
 }
 part(e,1,[]);
}
if(JSON.stringify(fails)!=="[[13,14],[14,15]]")throw Error("Incorrect exceptional inward shape");
const rows=[];
for(let b=2;b<=15;b++){
 const order=N+1-b;
 const cutoff=[[15,10],[20,11],[22,12],[25,13],[26,14],[27,15]].find(([min,k])=>order>=min&&d>=order-k);
 if(!cutoff){if(b!==15||order!==14)throw Error("Missing pinned predecessor");rows.push([b,order,"mixed star"]);continue;}
 if(d+1+order-cutoff[1]+1<=order&&![2,3].includes(b))throw Error("Unexpected center collision");
 rows.push([b,order,cutoff[1]]);
}
const cap=(b,h)=>U[b]-b+Math.ceil((h-1)/2);
for(let k=1;k<=14;k++){
 for(let b=1;b<=14-k;b++)if(cap(b,k+1)>12)throw Error("Plain outward left allowance");
 for(let h=k+1;h<=Math.min(6,2*k+1);h++)for(let b=1;b<=14-k;b++)if(cap(b,h)>12)throw Error("Adaptive outward left allowance");
}
for(const N of [52,53])for(const m of [26,27]){
 const D=m*N-N*(N-1)/2;
 const k=N===52&&m===27?3:2;
 if(m-Math.floor(D/(m-13))<U[15-k])throw Error("High inward after low-seat exclusion");
}
console.log(JSON.stringify({rowCounts,total:rowCounts.reduce((a,b)=>a+b),fails,rows,strict:4485531429-120-40-98,combined:4485531429-120-40-98+1051052637}));