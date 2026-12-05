"use strict";
const max=255, C=n=>n*(n-1)/2;
const bceil=n=>{let t=1,i=0;while(t<n){t*=2;i++;}return i;};
const lgs=Array.from({length:2*max+10},(_,i)=>bceil(i));
let n2=Array.from({length:max+1},(_,R)=>new Int32Array((max-R+1)**2));
let mapRows=0, fRows=0;
for(let R=1;R<=max;R++)for(let W=0;W<=max-R;W++)for(let V=0;V<=Math.min(R,W);V++){
 let n=C(R)*W;
 for(let f=1;2*f<V;f++){
  const p=W-V+2*f;
  
  n=Math.min(n,C(R)*p+C(Math.ceil(R/f))*(p*(W-p)+2)); fRows++;
 }
 n2[R][W*(max-R+1)+V]=n; mapRows++;
}
let rank=Array.from({length:max+1},()=>new Int32Array(max+1)),G=[];
let baseRows=0;
for(let m=1;m<=max;m++){
 const records=(BigInt(m)**BigInt(2*m+2)-1n).toString(2).length+4*m-1;
 let all=m-1;
 for(let R=1;R<=m;R++){
  let best=m-1;
  for(let W=0;W<=m-R;W++){
   const Z=m-R-W;
   const powers=Math.floor((2*m*m-R*R-W*W)/4);
   for(let V=0;V<=Math.min(R,W);V++){
    const E=n2[R][W*(max-R+1)+V]+C(R)*Z+((V+1)*W-C(V))*Z+(V+1)*Z*(Z+1)/2+powers+records;
    if(E>best)best=E; baseRows++;
   }
  }
  rank[m][R]=best+1; if(best>all)all=best;
 }
 G[m]=all+1;
}
G[0]=0;


const up=(x,d)=>{if(!Number.isSafeInteger(x)||x<0)throw Error("bad integer");return Math.floor((x+d-1)/d);};
let bad=[],slack=Infinity,at,count=0;
for(let a=12;a<=max;a++){
 const target=a+4,l=(target+[3,2,1][target%3])/3,d=target-l;
 const S=l*d*(d+1)/2-d*d-l*l-1;
 if(!(2*target-1-d*l<=-2 && l-d*(d+1)/2<=-2))throw Error('clean support');
 let M=-1,pt;
 for(let m=12;m<=a;m++){
  const c=a-m;count++;
  const mov=up(4*c*m*m+m**3+24*m*m,96);
  const di=up(36*c*c+3*m*m+4*c*m,48);
  const log=a+m+7*lgs[a+1]+12+c+up(m,6);
  const raw=up(c*c*(c+1),8)+mov+di+log;
  const abs=G[c]+c*c+mov+di+log;
  if(Math.min(raw,abs)>M){M=Math.min(raw,abs);pt=[m,raw,abs];}
 }
 const D=S-M-lgs[a+1];
 if(D<slack){slack=D;at=[a,S,M,pt];}
 if(D<=0)bad.push(a);
}
console.log(JSON.stringify({slack,at,bad,count,mapRows,fRows,baseRows}));
if(bad.length)throw Error("nonpositive margin");
console.log("uniform q=5 mod8 finite 12..255 PASS");