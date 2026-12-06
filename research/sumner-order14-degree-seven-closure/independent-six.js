"use strict";
// Literal complete audit: both five-vertex nonstar shapes, 16 orientations each,
// every labeled six-vertex tournament. No grafting, canonicalization or filters.
const F=[[0,1],[1,2],[2,3],[3,4]];
const Y=[[0,1],[0,2],[0,3],[3,4]];
const id=Array.from({length:6},()=>new Int8Array(6));
let k=0;
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){id[i][j]=1+k;id[j][i]=-1-k;k++;}
const plans=[[],[]];
function visit(a,used) {
 if(a.length<5){for(let i=0;i<6;i++)if(!(used>>i&1))visit([...a,i],used|1<<i);return;}
 for(const [j,E] of [F,Y].entries()) for(const [u,v] of E)plans[j].push(id[a[u]][a[v]]);
}
visit([],0);
function mask(H,P) {
 let M=0;
 for(let at=0;at<P.length;at+=4) {
  let z=0;
  for(let j=0;j<4;j++){const t=P[at+j];const forward=H>>(Math.abs(t)-1)&1;z|=(t>0?forward:1-forward)<<j;}
  M|=1<<z;
  if(M===65535)return M;
 }
 return M;
}
for(let H=0;H<(1<<15);H++) for(const P of plans) if(mask(H,P)!==65535)throw Error("missing at "+H);
console.log("32768 labeled hosts; both nonstar shapes, all 16 orientations each, 720 injections per shape");
