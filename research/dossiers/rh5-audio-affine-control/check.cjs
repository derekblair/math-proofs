'use strict';
const ok=x=>{if(!x)throw Error('bad transform')};
const scales=[[4,5],[1,1],[5,4]], shifts=[300,1000,1700,2400], slots=[[2400,2800],[4400,4800]], eps=40, clip=8000, length=13000;
let anchors=0,ord=0,min=Infinity,pad=Infinity,out=[];
for(const [num,den] of scales){
 const row=[];
 for(const b of shifts)for(let swap=0;swap<=1;swap++){
  const tri=([x,y])=>[x*num/den+b,y*num/den+b];
  const a=tri(slots[swap]),c=tri(slots[1-swap]), r=length-(clip*num/den+b);
  ok([...a,...c,r].every(Number.isInteger)&&r>=0);
  ok((a[0]<c[0])===(swap===0));ord++;row.push(a[0]);pad=Math.min(pad,r);
 }
 row.sort((a,b)=>a-b);
 for(let i=1;i<row.length;i++){const d=row[i]-row[i-1];ok(d>2*eps);min=Math.min(min,d)}
 anchors+=row.length;out.push(row);
}
console.log(JSON.stringify({anchors,orderChecks:ord,minOnsetSeparationMs:min,minTrailingPaddingMs:pad,onsetsByScale:out}));
