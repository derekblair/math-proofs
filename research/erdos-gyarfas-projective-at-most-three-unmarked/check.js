"use strict";

// Possible counts after the written local restrictions. Check both total
// Euler curvature and the face-incidence budget using integers only.
function check() {
  const failed={negativePentagons:0,tooFewVertices:0,notEnoughFaces:0};
  const survivors=[];
  const controls=[];
  for(let t=0;t<=3;t++)for(let q=0;q<=1;q++)
  for(let h=0;h<=4;h++)for(let s=0;s<=1;s++) {
    if(q>0&&(t>0||h>0||s>0)) continue;
    if(s>0&&(t>0||h>3)) continue;
    if(h>0&&(t>1||t===1&&h>2)) continue;
    const trianglesArePentagonNeighbors=t===3?0:t;
    let budget=15*t+3*trianglesArePentagonNeighbors+14*q+6*h+2*s-30;
    if(budget<0) continue;
    function testLong(minimum,remaining,long){
      const pentagons=6-3*t-2*q+s+long.reduce((acc,d)=>acc+d-6,0);
      const faces=t+q+h+s+pentagons+long.length;
      const largest=Math.max(t?3:0,q?4:0,pentagons>0?5:0,h?6:0,s?7:0,...long);
      const row={triangles:t,squares:q,hexagons:h,heptagons:s,long,pentagons,faces,largest};
      controls.push(row);
      if(pentagons<0) failed.negativePentagons++;
      else if(2*(faces-1)<4) failed.tooFewVertices++;
      else if(largest>=faces) failed.notEnoughFaces++;
      else survivors.push(row);
      for(let d=minimum;4*d-30<=remaining;d++)
        testLong(d,remaining-(4*d-30),[...long,d]);
    }
    testLong(9,budget,[]);
  }
  if(survivors.length)throw Error("a count profile survived");
  return {failed,checkRows:controls.length,survivors};
}

const powers=[4,8,16];
function lifts(length,unmarked,target){
 const marks=length-unmarked;
 return length+marks<=target && target<=length+2*marks;
}
function localControl(){
 const allowed=[];
 for(let length=3;length<=9;length++) {
  const cases=[];
  for(let u=0;u<=Math.min(3,length);u++)
    if(!powers.some(k=>lifts(length,u,k)))cases.push(u);
  allowed.push(cases);
 }
 const expected=[[1,3],[3],[0,1],[2,3],[3],[],[0,1]];
 if(JSON.stringify(allowed)!==JSON.stringify(expected))throw Error("short cycle arithmetic");
 for(const [l,u,k] of [[5,3,8],[7,2,16],[8,3,16],[9,3,16],[6,1,16]])
   if(!lifts(l,u,k))throw Error("adjacency arithmetic");
 return allowed;
}
console.log(JSON.stringify({local:localControl(),count:check()},null,2));
