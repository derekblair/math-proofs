"use strict";
const check=(x,d)=>{if(!x)throw Error(d);};
function le(p){
 let words=[],n=p.length;
 function walk(s,a){if(a.length===n){words.push(a);return;}for(let i=0;i<n;i++)if(!(s>>i&1)&&!(p[i]&~s))walk(s|1<<i,[...a,i]);}
 walk(0,[]);return words;
}
const fixture=[0,0,1,3,7,23], words=le(fixture), A=[0,1,2],B=[3,4,5],x=2,y=3;
const precedes=(o,a,b)=>o.indexOf(a)<o.indexOf(b);
const cross=words.filter(o=>precedes(o,y,x));
const event=words.filter(o=>A.filter(v=>v!==x).every(v=>precedes(o,v,x)));
const e0=event.filter(o=>precedes(o,0,1)).length, full0=words.filter(o=>precedes(o,0,1)).length;
check(words.length===11&&cross.length===2&&event.length===8&&e0===4&&full0===7,"port deletion counts");
let checks=0;
for(let m=1;m<=16;m++){
 const n=m+3,p=[0,0,3];
 for(let i=3;i<n;i++){
  let s=1;
  for(let j=3;j<i;j++)s|=1<<j;
  p.push(s);
 }
 const rows=Array.from({length:m+1},()=>[0,0]);
 for(let o of le(p)){const j=o.indexOf(2)-2;if(j<0||j>m)throw Error("rank support");rows[j][0]++;rows[j][1]+=+precedes(o,0,1);}
 for(let i=0;i<=m;i++){
  check(rows[i][0]>0&&rows[i][1]*(i+2)===rows[i][0]*(i+1),"prefix order drift");checks++;
 }
}
console.log({sixElementFixture:fixture,N:words.length,crossings:cross.length,gate:event.length,gatePairCount:e0,parentPairCount:full0,prefixRankChecks:checks});
