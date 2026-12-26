"use strict";
const max=543, C=n=>n*(n-1)/2;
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

let bad=[],good=[],details=[],min=Infinity;
for(let a=12;a<=max;a++){
 const target=a+7,l=(target+[3,2,1][target%3])/3,d=target-l;
 const S=l*d*(d+1)/2-d*d-l*l-1,L=lgs[2*(a+4)];
 if(!(2*target-1-d*l<=-2 && l-d*(d+1)/2<=-2))throw Error('clean support');
 let M=-1,pt;
 for(let m=0;m<=a;m+=m?2:2){
  const c=a-m;
  const mov=up(8*c*m*m+m**3+8*m*m,32);
  const di=up(5*c*c+3*m*m+3*c*m,1);
  const log=a+3*m+2*lgs[a+1]+22*c+60;
  const raw=up(c*c*(c+1),8)+mov+di+log;
  const abs=G[c]+c*c+mov+di+log;
  const ell=m+7,r=m/5,b=c,beta=Math.max(0,up(m*m,4)-Math.floor(m/2)),j=Math.min(b,beta);
  let unf=-1,N=0;
  for(let d=0;d<=b;d++){
   if((d===0)!==(b===0))continue;
   const n=d*(d+1)/2,f=b-d;
   const mark=m===2?b+9*d+10:m?up(m*m*b,4)+j*b+beta*d+Math.min(9*d,7*b+36)+up(m**3+8*m*m,32)+2*j+5*m+5*lgs[a+1]+6:Math.min(9*d,7*a+36)+4;
   const Y=ell*n-2*ell*f-d*d-ell*ell-3;
   if(n-f>=ell+2&&(d-2)*(ell-2)>=5&&Y>=mark+L)continue;
   let by= (b?rank[b][d]:0);
   if((m===0 || m===2) && b && a<=100){
     let B=-Infinity,count=0;
     for(let x=0;x<=Math.min(f,n);x++)for(let z=0;z<=f;z++)for(let R=0;R<=(a<=57 && x?Math.floor(d/2):0);R++){
       const alt=R*(2*d-2*R-1);
       const orbitLB=x && a<=57?(R?alt-2:d-1):0;
       const saving=Math.max(0,orbitLB-x);
       const gd=ell*n-1-(d*d+ell*ell+ell*z+ell*x+2-saving);
       if(n-x>=ell+2 && (d-2)*(ell-2)>=5 && gd>=mark+L)continue;
       const v=f-x,j=f-z;
       const cap=a>57?n:(R?Math.min(n,d+lgs[R+1]+2+alt):d);
       if(x>cap)continue;
       const Cx=x*(cap-x)+2 +v*(n+Math.min(C(x),d*x))+d*C(v);
       const Zq=(j?lgs[3*(Math.floor(d/2)+1)]+(j-1)*n+d*C(j):0)+z*(n+d*j);
       B=Math.max(B,Math.min(by,Cx,Zq));count++;
     }
     by=count?B+lgs[count]:-Infinity;
   }
   if(by>-Infinity){unf=Math.max(unf,by+mark);N++;}

  }
  if(N)unf+=lgs[N];else unf=-Infinity;
  const E=m?Math.min(raw,abs,unf):unf;
  if(E>M){M=E;pt=[m,raw,abs,unf];}
 }
 const margin=S-M-2*L;
 min=Math.min(min,margin);
 if(margin>0)good.push(a);else {bad.push(a);if(a%2===0||a>=105)details.push([a,margin,pt]);}
}
console.log(JSON.stringify({bad,minimum:min,exponents:good.length,first:good[0],mapRows,fRows,baseRows}));
if(bad.length)throw Error(JSON.stringify(details));console.log("q81 normal coarse 12..543 PASS");;

