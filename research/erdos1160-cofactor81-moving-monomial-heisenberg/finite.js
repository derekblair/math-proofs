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



function extra(a,m,v,b,d){
 let be=Math.floor(49*m*m/288),je=Math.min(b,be);
 // Common safe monomial and Heisenberg chart envelope; finite scout only.
 return m===6?3*b+3*d+2*v+18:up(m*m*b,12)+je*b+be*(d+v+1)+3*d+2*v+16+up(m**3+8*m*m,32)+up(3*m*m,16)+je+4*m+5*lgs[a+1]+5;
}
let failures=[],min=Infinity;
for(let a=8;a<=max;a++){
 const n=a+7,l=(n+[3,2,1][n%3])/3,d=n-l,S=l*d*(d+1)/2-d*d-l*l-1,L=lgs[2*(a+4)];
 let active=new Set(),uM=-Infinity,act=0;
 for(let m=6;m<=a-2;m+=2){
  let X=-Infinity;
  for(let j of [2,3,4])if(a-j>=m){
   const k=a-j,c=k-m;
   const E=up(8*c*m*m+m**3+8*m*m,32)+2*c*c+up(2*m*m,5)+c*m+8*a+12*lgs[a+1]+32;
   X=Math.max(X,E+Math.min(up(c*c*(c+1),8),G[c]+c*c));
  }
  X+=2;
  if(X+2*L<S) {uM=Math.max(uM,X);act++;}
  else active.add(m);
 }
 let U=-Infinity,who,bins=0;
 for(let M=8;M<=a;M+=2){
  let modes=[...active].filter(m=>m+2<=M).filter(m=>{
   let v=M-m,b=a-m,c=b-v;
   let W=up(8*c*v*v+v**3+8*v*v,32)+up(2*c*c+v*v+2*c*v,4)+b+4*lgs[a+1]+c+v+8;
   let Z=W+Math.min(up(c*c*(c+1),8),G[c]+c*c)+extra(a,m,v,b,c);
   if(Z+3*L<S){uM=Math.max(uM,Z);act++;return false;}return true;
  });
  if(!modes.length)continue;
  const u=a-M,ell=M+7;let R=-Infinity,pt,count=0;
  for(let d=0;d<=u;d++){
   if((d===0)!==(u===0))continue;
   let mark=-Infinity;
   for(let m of modes){
    const v=M-m,b=a-m,b3=v*v/4-v/2,j3=Math.min(u,b3);
    const C3=v===2?u+d:v*v*u/4+j3*u+(b3+1)*d+up(v**3+8*v*v,32)+2*j3+v+5*lgs[a+1]+2;
    const be=Math.floor(9*m*m/80),je=Math.min(b,be);
    const CE=extra(a,m,v,b,d);
    mark=Math.max(mark,C3+CE);
   }
   mark+=lgs[modes.length];
   const N=d*(d+1)/2,f=u-d,Y=ell*N-2*ell*f-d*d-ell*ell-3;
   if(N-f>=ell+2&&(d-2)*(ell-2)>=5&&Y>=mark+L)continue;
   const z=rank[u][d]+mark;
   if(z>R){R=z;pt=[d,mark,modes];}count++;
  }
  if(count){R+=lgs[count];bins++;if(R>U){U=R;who=[M,pt];}}
 }
 let D=S-Math.max(U+lgs[bins],uM+lgs[act])-L-1;
 min=Math.min(min,D);
 if(D<=0)failures.push([a,D,who]);
}
console.log(JSON.stringify({min,nfail:failures.length,head:failures.slice(0,6),tail:failures.slice(-6)}));
if(failures.length)throw Error('finite residual');
console.log('81 monomial/Heisenberg positive finite 8..383 PASS');

