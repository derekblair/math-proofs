"use strict";
const max=383, C=n=>n*(n-1)/2;
const bceil=n=>{let t=1,i=0;while(t<n){t*=2;i++;}return i;};
const lgs=new Proxy([], {get(_t,k){return bceil(Number(k));}});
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




const small=[0,0,1,3,4,6,9,12,16,24,36];
let failures=[],min=Infinity;
for(let a=5;a<=max;a++){
 const n=a+7,l=(n+[3,2,1][n%3])/3,d0=n-l,S=l*d0*(d0+1)/2-d0*d0-l*l-1,L=lgs[2*(a+4)];
 if(!(2*n-1-d0*l<=-2&&l-d0*(d0+1)/2<=-2))throw Error('clean');
 let E=-Infinity;
 for(let v=2;v<=a;v+=2){
  const u=a-v,ell=v+7;
  let W=up(8*u*v*v+v**3+8*v*v,32)+up(2*u*u+v*v+2*u*v,4)+a+4*lgs[a+1]+u+v+8;
  let Z=W+Math.min(up(u*u*(u+1),8),Math.min(G[u],small[u]??Infinity)+u*u)+3*u+2*v+8;
  let R=-Infinity,count=0;
  for(let d=0;d<=u;d++){
   if((d===0)!==(u===0))continue;
   const b3=v*v/4-v/2,j3=Math.min(u,b3);
   const C3=v===2?u+d:v*v*u/4+j3*u+(b3+1)*d+up(v**3+8*v*v,32)+2*j3+v+5*lgs[a+1]+2;
   const mark=C3+3*d+2*v+8;
   const N=d*(d+1)/2,f=u-d,Y=ell*N-2*ell*f-d*d-ell*ell-3;
   if(N-f>=ell+2&&(d-2)*(ell-2)>=5&&Y>=mark+L)continue;
   R=Math.max(R,Math.min(rank[u][d],small[u]??Infinity)+mark);count++;
  }
  if(count)R+=lgs[count];
  E=Math.max(E,Math.min(Z,R));
 }
 const D=S-E-L-lgs[Math.floor(a/2)];
 min=Math.min(min,D);
 if(D<=0)failures.push([a,D]);
}
console.log(JSON.stringify({min,nfail:failures.length,head:failures.slice(0,6),tail:failures.slice(-6)}));
if(failures.length)throw Error('finite residual');
console.log('81 zero exception finite 5..383 PASS');
