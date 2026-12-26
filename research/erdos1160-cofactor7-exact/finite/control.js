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

const bin=Array.from({length:max+1},()=>[]);
for(let i=0;i<=max;i++)for(let j=0;j<=i;j++)bin[i][j]=j===0||j===i?1n:bin[i-1][j-1]+bin[i-1][j];
const logBig=n=>n<=1n?0:(n-1n).toString(2).length;
function modes(a,k,r,non){
 let abs=-1,raw=-1,rows=0;
 const c=k-3*r;
 for(let s=0;s<=c;s++){
  const x=c-s,cap=Math.floor(s/2);
  const j=Math.min(cap,Math.max(0,Math.floor((2*s-x)/4)));
  const f=q=>q*(2*s-2*q-x);
  const q=Math.max(f(j),f(Math.min(cap,j+1)));
  for(let T=1;T<=r;T++){
   const Y=r-T;
   if(non && (T%2||Y%2))continue;
   for(let t=0;t<=T;t++){
    const u=T-t;
    if(non&&t!==u)continue;
    for(let y=0;y<=Y;y++){
     const z=Y-y;
     if(non&&y!==z)continue;
     const vW=s*t+T+C(t)+2*C(u)+t*u,vU=s*u+T+2*C(t)+C(u)+t*u;
     let E=x*3*t*u+3*y*vW+3*z*vU+3*(s+t+u)*(C(y)+C(z))
           +3*Math.max(2*t+u+1,t+2*u+1)*y*z+3*Math.max(t,u)*x*Y
           +logBig(bin[x+Y][x]*bin[Y][y]);
     if(non)E+=s*x+t*(x+3*Y)+c+3*t*t+4+lgs[s+1]+q;
     abs=Math.max(abs,E+x*(2*c-x));raw=Math.max(raw,E+s*x*c/2);rows++;
    }
   }
  }
 }
 return rows?[raw+bceil(rows),abs+bceil(rows)+G[c]]:[-Infinity,-Infinity];
}
let bad=[];
let minSlack=Infinity, at=null;
for(let a=41;a<=max;a++){
 const m=a+3,z0=[-3,-2,-1][m%3],l=(m-z0)/3,kc=m-l;
 const clean=l*kc*(kc+1)/2-kc*kc-l*l-1,L=lgs[a+2];
 if(!(2*m-1-kc*l<=-2 && l-kc*(kc+1)/2<=-2))throw Error('clean');
 let M=-1,R=0,pt=null;
 for(let r=2;25*r<2*a;r++){
  const b=a-3*r,ell=3*r+3,j=Math.min(b,3*r*(r-1)/2);
  let low=-1,un=0,dr=null;
  for(let d=0;d<=b;d++){
   if((d===0)!==(b===0))continue;
   const e=b-d,n=d*(d+1)/2;
   let mark=r===0?d:r===1?1:r*r*b+j*b+(3*r*(r-1)/2+1)*d+Math.ceil(3*r**3/4+3*r*r/2)+2*j+2*r+5*lgs[a+1]+1;
   const Y=ell*n-2*ell*e-d*d-ell*ell-3;
   if(n-e>=ell+2 && (d-2)*(ell-2)>=5 && Y>=mark+L)continue;
   const Q=(b?rank[b][d]:0)+mark;if(Q>low){low=Q;dr=d;}un++;
  }
  if(un)low+=bceil(un);
  let X=low,raw=-Infinity,abs=-Infinity;
  if(r>0){
   let A=modes(a,a,r,false),B=25*r<2*(a-1)?modes(a,a-1,r,true):[-Infinity,-Infinity];
   raw=Math.max(A[0],B[0])+1;abs=Math.max(A[1],B[1])+1;
   X=Math.min(low,raw,abs);
  }
  if(X>M){M=X;pt=[r,low,raw,abs,dr];}R++;
 }
 let slack=clean-M-bceil(R)-L-1;
 if(slack<minSlack){minSlack=slack;at=[a,pt,clean];}
 if(slack<=0)bad.push(a);

}
console.log("mixed remainder minimum slack",minSlack,JSON.stringify(at));
if(bad.length)throw Error("failed "+JSON.stringify(bad));
console.log("finite mixed 41..255 PASS");
