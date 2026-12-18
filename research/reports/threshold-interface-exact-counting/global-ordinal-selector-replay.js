'use strict';
let x=7191746;const rng=m=>{x=(Math.imul(x,1664525)+1013904223)>>>0;return (x>>>8)%m;};
let fixtures=0,queries=0,passes=0,weightedBlocks=0;
const less=(a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:a[1]-b[1];
for(let t=0;t<480;t++){
 const n=2+rng(100),d=1+rng(19), or=Array.from({length:n},(_,i)=>[BigInt(rng(11)-5)<<96n,i]);
 const blocks=[];for(let a=0;a<n;a+=d)blocks.push(or.slice(a,a+d));
 const literal=[...or].sort(less);
 for(let z=0;z<10;z++){
  const k=rng(n);let lo=null,hi=null,p;
  for(;;){
   const cur=blocks.map(B=>B.filter(x=>(lo===null||less(lo,x)<0)&&(hi===null||less(x,hi)<0)).sort(less));
   const L=cur.reduce((v,b)=>v+b.length,0);
   const med=cur.filter(b=>b.length).map(b=>[b[Math.floor((b.length-1)/2)],b.length]).sort((a,b)=>less(a[0],b[0]));
   weightedBlocks+=med.length;passes++;
   let w=0;for(const [key,weight] of med){w+=weight;if(2*w>=L){p=key;break;}}
   const live=cur.flat(), below=live.filter(x=>less(x,p)<=0).length, above=live.filter(x=>less(x,p)>=0).length;
   if(4*Math.min(below,above)<L)throw Error('quarter bound');
   const exact=blocks.reduce((a,b)=>a+b.filter(x=>less(x,p)<0).length,0);
   if(exact===k)break;
   if(exact<k)lo=p;else hi=p;
  }
  if(less(p,literal[k]))throw Error('ordinal mismatch');
  queries++;
 }
 fixtures++;
}
console.log(JSON.stringify({fixtures,queries,passes,weightedBlocks}));